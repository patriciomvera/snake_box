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
private def s31099 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 8560181070686570725444) (lf 57349)) (node (lf 1351817) (lf 1080987068958376032) (lf 1351817) (lf 1351817)) (node (lf 57729259970569) (lf 864790092823658548) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 7674521149379438624776) (lf 16443547813) (lf 16443547813))) (node (node (lf 9740205138888510980100) (lf 3391869) (lf 9003074076237361938520) (lf 9740205138888510980100)) (node (lf 1581201) (lf 8855256889685120040976) (lf 1581201) (lf 1581201)) (node (lf 8707854107422429315212) (lf 963875881695756352) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114734831) (lf 7231790286609372577804) (lf 17114734831) (lf 17114734831))) (node (node (lf 5435957257) (lf 878307490923020316) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 810733703155580956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974708232082422267924) (lf 140746615382024) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 65427854778423) (lf 8781541973183208931348) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 237595) (lf 100066497888310) (lf 237595) (lf 237595)) (node (lf 1581247) (lf 9371810775139363586092) (lf 1581247) (lf 1581247)) (node (lf 6510321749) (lf 140754334285892) (lf 6510321749) (lf 6510321749)) (node (lf 3449251) (lf 9002947946860493013028) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 3473749) (lf 8707908145663846449220) (lf 1597579)) (node (lf 15771984011) (lf 6715317483540607893520) (lf 15771984011) (lf 15771984011)) (node (lf 119310502125705) (lf 1008905280899776564) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577847527) (lf 7674674271766769500168) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143965709) (lf 774708755769425936) (lf 1153056760375722092) (lf 42333143965709)) (node (lf 31339638579237) (lf 9371846788543219826704) (lf 31339638579237) (lf 31339638579237)) (node (lf 130855441318030) (lf 9371909869724328706120) (lf 130855441318030) (lf 130855441318030)) (node (lf 141303419363565) (lf 8781478918390379118604) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12013723795) (lf 1080971123422527516) (lf 12013723795) (lf 12013723795)) (node (lf 12953526455) (lf 9371810766343270563868) (lf 12953526455) (lf 12953526455)) (node (lf 135804250415255) (lf 140754333892628) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986815033) (lf 1153049057888632852) (lf 7986815033) (lf 7986815033))) (node (node (lf 1556622) (lf 1080969474624847936) (lf 1556622) (lf 1556622)) (node (lf 1153027620231151800) (lf 1144008871808827436) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8523604055) (lf 1130531064315183192) (lf 8523604055) (lf 8523604055)) (node (lf 3490077) (lf 8707800042780114944038) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3440993) (lf 1153035867104346182) (lf 11074084997)) (node (lf 12684992653) (lf 774698306382430224) (lf 12684992653) (lf 12684992653)) (node (lf 7181279307) (lf 9371846809433940754486) (lf 7181279307) (lf 7181279307)) (node (lf 7449976939) (lf 7969885227341442498568) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552966797) (lf 900827137522073616) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702859493557) (lf 8855446040869469945872) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027432137) (lf 1008923970718318676) (lf 14027432137) (lf 14027432137)) (node (lf 111830139851395719213236274) (lf 1153051256375050252) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 98966516703364) (lf 1008913530458210348) (lf 98966516703364) (lf 98966516703364)) (node (lf 1564851) (lf 85770229153820) (lf 1564851) (lf 1564851)) (node (lf 729175) (lf 1130537657895387172) (lf 729175) (lf 729175)) (node (lf 14020088513050675347548) (lf 8707745990788493377558) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1400995) (lf 1080973874818842696) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 7527136368864564609070) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 1108015258624950299) (lf 1925349) (lf 1925349)) (node (lf 3522861) (lf 7969885253729721565240) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2617434119) (lf 3342703) (lf 8781623070961850581072) (lf 2617434119)) (node (lf 11745452175) (lf 9371729694952907980816) (lf 11745452175) (lf 11745452175)) (node (lf 100344827939109294114947084) (lf 8855337980866691924032) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873101) (lf 9002983960264349253640) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1187983) (lf 79173159247888) (lf 1187983) (lf 1187983)) (node (lf 65424633258023) (lf 774704906136551452) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709085524113) (lf 1130485978969063432) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443654372) (lf 7305739396888977145876) (lf 16443654372) (lf 16443654372))) (node (node (lf 466967) (lf 98961684193332) (lf 466967) (lf 466967)) (node (lf 8389107757) (lf 8264952087519248678956) (lf 8389107757) (lf 8389107757)) (node (lf 761931) (lf 1130531062167699512) (lf 761931) (lf 761931)) (node (lf 1148555360443678910) (lf 1153051257046138902) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 30239724199943) (lf 1144026463994478659) (lf 30239724199943) (lf 30239724199943)) (node (lf 1646665) (lf 1144009971320127534) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 6789041405042750504968) (lf 7852597349) (lf 7852597349)) (node (lf 3522875) (lf 8707908139066776682552) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 1153030369411907652) (lf 77978150488493595035746308)) (node (lf 1515657) (lf 1144037459110920259) (lf 1515657) (lf 1515657)) (node (lf 57730333745161) (lf 900818889842688052) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944167) (lf 7305649318299359805448) (lf 7449944167) (lf 7449944167))) (node (node (lf 900799099506311300) (lf 3506557) (lf 1153055659521900632) (lf 900799099506311300)) (node (lf 1080969475363537040) (lf 7527136352371890192400) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 14027415695) (lf 9371954901322555981888) (lf 14027415695) (lf 14027415695)) (node (lf 17114718439) (lf 8559955859918876213260) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956873) (lf 918820090991370268) (lf 9731956873) (lf 9731956873)) (node (lf 35737953558581) (lf 819740899725983772) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426780905495) (lf 1130531059214909452) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310323383) (lf 7969930269934786052116) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1946329101) (lf 900825483422752832) (lf 1946329101) (lf 1946329101)) (node (lf 17114325175) (lf 9371846803936382615596) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 1130531063107223622) (lf 6241820749) (lf 6241820749)) (node (lf 3383707) (lf 1153051257985663012) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3408215) (lf 9003074065242245660740) (lf 1089541)) (node (lf 59926403915789) (lf 702640712344371216) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 7379562420672666271798) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 8781478916191355863048) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321394720907) (lf 783705504496336912) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339638464533) (lf 8855355968876922372112) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535388905489) (lf 9372026963314640552008) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194345) (lf 9076680866765797359628) (lf 16175194345) (lf 16175194345))) (node (node (lf 1220629) (lf 1144003926019784732) (lf 1220629) (lf 1220629)) (node (lf 499763) (lf 8265042150715703230492) (lf 499763) (lf 499763)) (node (lf 1108004270019068102) (lf 1130522263792844822) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 7852466233) (lf 1153055654958497812) (lf 7852466233) (lf 7852466233))) (node (node (lf 794653) (lf 107215269625920) (lf 794653) (lf 794653)) (node (lf 680003) (lf 7896017207143898185774) (lf 680003) (lf 680003)) (node (lf 12986944728738600517712) (lf 1130537661385048152) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227941) (lf 9076770953051996094502) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3195235) (lf 9076770970644182138950) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 774698309066784784) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 100063880314934) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 9002902895471056437256) (lf 16040943819) (lf 16040943819))) (node (node (lf 7527046286980976582794) (lf 89619862028304) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 134702859460757) (lf 9372026932528314974224) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101206729) (lf 1144046255204073556) (lf 15101206729) (lf 15101206729)) (node (lf 16577880275) (lf 1153022669206519822) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642899) (lf 94566322036780) (lf 14429642899) (lf 14429642899)) (node (lf 2056371) (lf 963856090486456348) (lf 2056371) (lf 2056371)) (node (lf 5973385289) (lf 1130512369261789222) (lf 5973385289) (lf 5973385289)) (node (lf 114852565098911132447113276) (lf 8560181045397803286550) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10773348927599370608674) (lf 1144024269602144328) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1026930679425286276) (lf 8855301942174068244526) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925351) (lf 140753327054956) (lf 1925351) (lf 1925351)) (node (lf 3195187) (lf 7969930289725995352120) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 8707908152260916215888) (lf 10134560903)) (node (lf 131403384971407) (lf 810727103401459728) (lf 131403384971407) (lf 131403384971407)) (node (lf 112713566560397) (lf 7896125303430559924288) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994218402152620) (lf 8781695088973470040072) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1171591) (lf 1144021517400522768) (lf 1171591) (lf 1171591)) (node (lf 93696104730989123407855638) (lf 7527055294175667142684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 882780298318929928) (lf 1728595) (lf 1728595)) (node (lf 134706416615604) (lf 8707691946493453205524) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 5973155863) (lf 1008913530995081268) (lf 5973155863) (lf 5973155863)) (node (lf 12953559197) (lf 819749695819005996) (lf 12953559197) (lf 12953559197)) (node (lf 778267) (lf 1130538758749208632) (lf 778267) (lf 778267)) (node (lf 141303419248833) (lf 7674593222366639472676) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 12282355879) (lf 131948912214083) (lf 12282355879) (lf 12282355879)) (node (lf 40136939708425) (lf 1008901982364893230) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 6789068426640514777096) (lf 7315693605) (lf 7315693605)) (node (lf 3440961) (lf 1153049060304551992) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 9002947964452679057476) (lf 1335429)) (node (lf 1044936279761125512) (lf 131954482577520) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 114912455614661) (lf 8855355988668131672116) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 9002749773083725561864) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476770955) (lf 3408255) (lf 1153051262549065832) (lf 11476770955)) (node (lf 92487031301390908245950482) (lf 8855301925681393827856) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16040681671) (lf 8265060189303468556360) (lf 16040681671) (lf 16040681671)) (node (lf 62129856946281) (lf 6789149493632830849036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114908697043081) (lf 107212853379100) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362543159) (lf 9371765730346996776988) (lf 4362543159) (lf 4362543159)) (node (lf 103367511405016791359471638) (lf 1130494775464869902) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1144050111280234678) (lf 1153035863748902932) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 120956816359564) (lf 105558753935395) (lf 120956816359564) (lf 120956816359564)) (node (lf 1581121) (lf 9371864818334892130348) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 1130538759688732742) (lf 6241755165) (lf 6241755165)) (node (lf 3293449) (lf 9002839861568947552294) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3539287) (lf 1153055658179723332) (lf 4630585349)) (node (lf 11611234469) (lf 702640715028725776) (lf 11611234469) (lf 11611234469)) (node (lf 119311039013001) (lf 8265006136212335362102) (lf 119311039013001) (lf 119311039013001)) (node (lf 7584161865) (lf 7674728314962298044424) (lf 7584161865) (lf 7584161865))) (node (node (lf 86321394720901) (lf 819744752043212816) (lf 86321394720901) (lf 86321394720901)) (node (lf 64324987297813) (lf 1008885487811330064) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192777) (lf 1144026463994544204) (lf 62128917192777) (lf 62128917192777)) (node (lf 17248952557) (lf 7969930265536739541004) (lf 17248952557) (lf 17248952557))) (node (node (lf 46732801187861) (lf 864785690951942188) (lf 46732801187861) (lf 46732801187861)) (node (lf 516139) (lf 918820091528314908) (lf 516139) (lf 516139)) (node (lf 1108003719927611542) (lf 140754333909014) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1693418338057388088) (lf 7305658333195195957270) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 794641) (lf 918844280247222339) (lf 794641) (lf 794641)) (node (lf 1728707) (lf 7084369475098456277038) (lf 1728707) (lf 1728707)) (node (lf 141302345441489) (lf 1130533264412213352) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211559) (lf 7305793459875714990136) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7231862348606289805445) (lf 3211625) (lf 9076843028238220197958) (lf 7231862348606289805445)) (node (lf 34637770711055) (lf 7084333429808762830864) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388921925) (lf 1008906380411404342) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792478797) (lf 8560226073697495678984) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9961448974183116652550) (lf 963877532305375248) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857885867424759956) (lf 6715389547731715719196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206673) (lf 1080987064193646688) (lf 15101206673) (lf 15101206673)) (node (lf 7852679221) (lf 1153051256509267982) (lf 7852679221) (lf 7852679221))) (node (node (lf 14429905047) (lf 900827139535339566) (lf 14429905047) (lf 14429905047)) (node (lf 4362575925) (lf 9371954881531346681884) (lf 4362575925) (lf 4362575925)) (node (lf 123709622509769) (lf 1130534359494672422) (lf 123709622509769) (lf 123709622509769)) (node (lf 14093884496544902529086) (lf 8707800033984021921814) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12148121765) (lf 1008918473160097859) (lf 12148121765) (lf 12148121765)) (node (lf 12027736542807803314182) (lf 8265042160611307880494) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990891) (lf 140754334629998) (lf 1990891) (lf 1990891)) (node (lf 3506485) (lf 9002947957855609290808) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13355835527) (lf 3408249) (lf 9003074071839315427408) (lf 13355835527)) (node (lf 1581231) (lf 810727106085814288) (lf 1581231) (lf 1581231)) (node (lf 130306960662733) (lf 9371864829330008408128) (lf 130306960662733) (lf 130306960662733)) (node (lf 1080994217999302828) (lf 9003074032256896827400) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 9346855575561) (lf 783715955829489692) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669491) (lf 8855220867485170778140) (lf 135802102669491) (lf 135802102669491)) (node (lf 16309182611) (lf 1130517864806744072) (lf 16309182611) (lf 16309182611)) (node (lf 7986896983) (lf 7305793440084505690132) (lf 7986896983) (lf 7986896983))) (node (node (lf 3825377289) (lf 98964368547892) (lf 3825377289) (lf 3825377289)) (node (lf 1564735) (lf 9371765739143089799212) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 1130512371275055172) (lf 1810643) (lf 1810643)) (node (lf 1157564758318907584) (lf 7674728330355460833316) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 12416508069) (lf 1008923970718318659) (lf 12416508069) (lf 12416508069)) (node (lf 57730333745223) (lf 8264961099116549947444) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906709733) (lf 7969660047360073564168) (lf 15906709733) (lf 15906709733)) (node (lf 3178821) (lf 1153051259327840312) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 8707836088069808390212) (lf 1335431)) (node (lf 7181033515) (lf 139651063988348) (lf 7181033515) (lf 7181033515)) (node (lf 119311039013063) (lf 1080962874132299828) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040927463) (lf 7674593206973476683784) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 3539327) (lf 9076870070726705397868) (lf 13624500363)) (node (lf 16308953267) (lf 900799095949033488) (lf 16308953267) (lf 16308953267)) (node (lf 130855844004038) (lf 1080973869248577608) (lf 130855844004038) (lf 130855844004038)) (node (lf 1657386792662171728) (lf 7674674273965792755724) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 82814444134824463330082835) (lf 1008892084880957468) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 466997) (lf 7896071240443822080028) (lf 466997) (lf 466997)) (node (lf 135804250415315) (lf 1130504671472320532) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986913385) (lf 1153040261795479572) (lf 7986913385) (lf 7986913385))) (node (node (lf 12819030159) (lf 963875879145463872) (lf 12819030159) (lf 12819030159)) (node (lf 17248559295) (lf 8855446056262632734764) (lf 17248559295) (lf 17248559295)) (node (lf 14832738461) (lf 1130533262801600592) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 1153029267886997542) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 8707800060372300988486) (lf 4630683653)) (node (lf 130303739125925) (lf 6715389541134645952528) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 900819986669961270) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175145189) (lf 9002893888271801679880) (lf 16175145189) (lf 16175145189))) (node (node (lf 112711552868493) (lf 864770297789153296) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702591025331) (lf 8265105194513416765456) (lf 134702591025331) (lf 134702591025331)) (node (lf 12396716473473078755400) (lf 1008918475039309900) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175145169) (lf 8560262104693537964044) (lf 16175145169) (lf 16175145169))) (node (node (lf 85771907383428) (lf 94563637682220) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564861) (lf 9371864809538799108124) (lf 1564861) (lf 1564861)) (node (lf 5973401685) (lf 1130517866685792292) (lf 5973401685) (lf 5973401685)) (node (lf 1040507) (lf 7305793441184017317910) (lf 1040507) (lf 1040507))) (node (node (lf 319523) (lf 963880277192015939) (lf 319523) (lf 319523)) (node (lf 46734412128261) (lf 8264961095818015064110) (lf 46734412128261) (lf 46734412128261)) (node (lf 140752589652176) (lf 140754334580840) (lf 140752589652176) (lf 140752589652176)) (node (lf 3375405) (lf 8707746009480191049784) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617319431) (lf 3359083) (lf 1153055658313941062) (lf 2617319431)) (node (lf 11142328842320922066958) (lf 7895990169053459496976) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928820162573) (lf 7527172407557188288576) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722466349) (lf 9076734907762302648328) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731956875) (lf 1080953530431176720) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 774704903452196892) (lf 1499191) (lf 1499191)) (node (lf 132506252353741) (lf 137997836312584) (lf 132506252353741) (lf 132506252353741)) (node (lf 8389566517) (lf 1153003977911222292) (lf 8389566517) (lf 8389566517))) (node (node (lf 1543675913) (lf 864790088998453300) (lf 1543675913) (lf 1543675913)) (node (lf 4094074925) (lf 7895990184446622285868) (lf 4094074925) (lf 4094074925)) (node (lf 123159866687688) (lf 1130511270958104632) (lf 123159866687688) (lf 123159866687688)) (node (lf 141304358953199) (lf 8707908120375079010326) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 99517413499013) (lf 1080976073842098252) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503794375) (lf 7896125293534955274286) (lf 15503794375) (lf 15503794375)) (node (lf 1990819) (lf 6789032397843495747592) (lf 1990819) (lf 1990819)) (node (lf 3506487) (lf 8707836081472738623544) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1122313) (lf 3506553) (lf 8707908156658962727000) (lf 1122313)) (node (lf 1581229) (lf 7527091316375616405520) (lf 1581229) (lf 1581229)) (node (lf 8707854109071898132676) (lf 105561438453824) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438324271) (lf 9076897037348888281096) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5435957263) (lf 819744752848519196) (lf 5435957263) (lf 5435957263)) (node (lf 135801968418967) (lf 7527082315773431414812) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327135043605) (lf 1130533257969762312) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800631) (lf 1153029266679037972) (lf 8523800631) (lf 8523800631))) (node (node (lf 729097) (lf 963870381587324982) (lf 729097) (lf 729097)) (node (lf 4228309039) (lf 7896071249239915102252) (lf 4228309039) (lf 4228309039)) (node (lf 2056403) (lf 1130531062973005892) (lf 2056403) (lf 2056403)) (node (lf 3195139) (lf 8560181053094384680996) (lf 3195139) (lf 3195139))) (node (node (lf 12416508041) (lf 117660831416406) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874309) (lf 864790090139303988) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 1153002877594271752) (lf 16443613413) (lf 16443613413)) (node (lf 3342661) (lf 1153055657374416952) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90117) (lf 3342663) (lf 8707755023276515573828) (lf 90117)) (node (lf 1908901) (lf 123156242071648) (lf 1908901) (lf 1908901)) (node (lf 57730333810761) (lf 9371810779537410097204) (lf 57730333810761) (lf 57730333810761)) (node (lf 15369543845) (lf 7969669054559328321544) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490004103) (lf 3416479) (lf 9076861052532334362712) (lf 13490004103)) (node (lf 1974465) (lf 819734305340571664) (lf 1974465) (lf 1974465)) (node (lf 8707854109071898083468) (lf 9371909865326282195008) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735727) (lf 7305577262904345001996) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 79724190736521) (lf 900805692213452828) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076626847213796245654) (lf 7084369465202851627036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400518164) (lf 140754333794312) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204310421719) (lf 9002902902068126203924) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 221203) (lf 100063880175670) (lf 221203) (lf 221203)) (node (lf 17114341567) (lf 8265042159511796252716) (lf 17114341567) (lf 17114341567)) (node (lf 6510321741) (lf 1130517868967493702) (lf 6510321741) (lf 6510321741)) (node (lf 3482023) (lf 9076734923155465437220) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 3490133) (lf 9003056050843736145988) (lf 1335443)) (node (lf 8633859947400709554314) (lf 7084252365015470014480) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 9371954894725486215220) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 7969822176946659196936) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217707533) (lf 774698305241579536) (lf 1153056760912593012) (lf 42334217707533)) (node (lf 64325255864371) (lf 918813494458548240) (lf 64325255864371) (lf 64325255864371)) (node (lf 1712209) (lf 1008916276016054344) (lf 1712209) (lf 1712209)) (node (lf 16175194349) (lf 9076626823570268815372) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161207443) (lf 89620667662364) (lf 14161207443) (lf 14161207443)) (node (lf 12953526453) (lf 7527172387765978988572) (lf 12953526453) (lf 12953526453)) (node (lf 118211661586583) (lf 1130494776001740822) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986683961) (lf 9003074038853966594068) (lf 7986683961) (lf 7986683961))) (node (node (lf 12751913102) (lf 1080969471201927232) (lf 12751913102) (lf 12751913102)) (node (lf 565315) (lf 7084360467899201519662) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 1062968266563715099) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 9002947947960004640806) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 8560262136579375169606) (lf 13221568645)) (node (lf 15906349229) (lf 7895981161854204739600) (lf 15906349229) (lf 15906349229)) (node (lf 5167996939) (lf 8265060179407863906358) (lf 5167996939) (lf 5167996939)) (node (lf 7449960491) (lf 8560181037701221892104) (lf 7449960491) (lf 7449960491))) (node (node (lf 6346382602072256233604) (lf 918823943845543952) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101716973625493) (lf 1008885489690476560) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206733) (lf 1080987063388209236) (lf 15101206733) (lf 15101206733)) (node (lf 16577896691) (lf 1153055654421626892) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 1080958479508570156) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 1144000075715477532) (lf 1564843) (lf 1564843)) (node (lf 6510288981) (lf 1130538757407031332) (lf 6510288981) (lf 6510288981)) (node (lf 14020088513050675347516) (lf 1153029266813255702) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1466531) (lf 109959484866627) (lf 1466531) (lf 1466531)) (node (lf 1026932878649893058) (lf 864786791604420654) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990885) (lf 1108015258960576620) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 8560181064089500958776) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764917767) (lf 3375473) (lf 9002983999846767853648) (lf 4764917767)) (node (lf 11745419407) (lf 7084360451406527102992) (lf 11745419407) (lf 11745419407)) (node (lf 100344827939107644646129676) (lf 900825486912454720) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823949) (lf 9076770936559321677832) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1171595) (lf 107212048400400) (lf 1171595) (lf 1171595)) (node (lf 65425170161703) (lf 9371720694350722990108) (lf 65425170161703) (lf 65425170161703)) (node (lf 132505178546321) (lf 1130493675550572552) (lf 132505178546321) (lf 132505178546321)) (node (lf 134706416615604) (lf 7674674278363839266836) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 729111) (lf 107214463991860) (lf 729111) (lf 729111)) (node (lf 8389107741) (lf 8855247897879028072492) (lf 8389107741) (lf 8389107741)) (node (lf 761883) (lf 1130533261190987832) (lf 761883) (lf 761883)) (node (lf 141304358904033) (lf 1153052356557783062) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 10847144912193109418018) (lf 117653516222531) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535120453701) (lf 8265105211006091182126) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258181) (lf 9076437670186895654920) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 8781695115361749106744) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 7969930296323065118788) (lf 1106053)) (node (lf 1908921) (lf 1144037463741677664) (lf 1908921) (lf 1908921)) (node (lf 99135754527527676485877828) (lf 9371846808334429126708) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274567) (lf 7674584199774221926408) (lf 7047274567) (lf 7047274567))) (node (node (lf 1006739467) (lf 3539325) (lf 1153056759033544792) (lf 1006739467)) (node (lf 1466419) (lf 864770298930003984) (lf 1466419) (lf 1466419)) (node (lf 16040730823) (lf 1080969472007602240) (lf 16040730823) (lf 16040730823)) (node (lf 17114718383) (lf 8707529812508821061644) (lf 17114718383) (lf 17114718383))) (node (node (lf 114908697059465) (lf 918841536836894748) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825655861) (lf 7896026204447548293148) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151174) (lf 1062926486128656396) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310192311) (lf 8560226080294565445652) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 85837127663780156267462668) (lf 900827140743299136) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564847) (lf 918828887621337132) (lf 1564847) (lf 1564847)) (node (lf 8389369941) (lf 1130533262130511942) (lf 8389369941) (lf 8389369941)) (node (lf 3178761) (lf 1153055656032239652) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3424599) (lf 9076861041537218084932) (lf 872488965)) (node (lf 11068316684945203691532) (lf 7895909104260166680592) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119310502109321) (lf 7527136373262611120182) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 9002839845076273135624) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787531) (lf 878297594512916496) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325255864357) (lf 918813497142902800) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192781) (lf 1144024264971616328) (lf 62128917192781) (lf 62128917192781)) (node (lf 17248952559) (lf 7674737324360576057356) (lf 17248952559) (lf 17248952559))) (node (node (lf 3557007381) (lf 1144000075715338268) (lf 3557007381) (lf 3557007381)) (node (lf 499755) (lf 8855337961075482624028) (lf 499755) (lf 499755)) (node (lf 972895731106496662) (lf 1130531059885998102) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7047159865) (lf 1153056754470141972) (lf 7047159865) (lf 7047159865))) (node (node (lf 4362313745) (lf 1144019866924613667) (lf 4362313745) (lf 4362313745)) (node (lf 1614019) (lf 8264952088618760306734) (lf 1614019) (lf 1614019)) (node (lf 123709890961617) (lf 1130538760896692312) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309861) (lf 9076861025044543668262) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 1153040265150922822) (lf 11074183301)) (node (lf 1433647) (lf 9371720687753653223440) (lf 1433647) (lf 1433647)) (node (lf 1925323) (lf 1144014369366638646) (lf 1925323) (lf 1925323)) (node (lf 16040943787) (lf 9076689871766028861448) (lf 16040943787) (lf 16040943787))) (node (node (lf 7527046286980775231620) (lf 79170474893328) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322458773) (lf 1143993478646038544) (lf 134702322458773) (lf 134702322458773)) (node (lf 16174948553) (lf 8855446079352376918102) (lf 16174948553) (lf 16174948553)) (node (lf 16577880243) (lf 9002947934765865107470) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145171) (lf 107213927448620) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056363) (lf 9371909845535072895004) (lf 2056363) (lf 2056363)) (node (lf 729173) (lf 1130517866820010022) (lf 729173) (lf 729173)) (node (lf 2089087) (lf 1153030366324899862) (lf 2089087) (lf 2089087))) (node (node (lf 10773348923200854310916) (lf 112155823800387) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026932878448541828) (lf 864786794288775214) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990887) (lf 140754334613612) (lf 1990887) (lf 1990887)) (node (lf 3375413) (lf 8560226100085774745656) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355786375) (lf 3359091) (lf 9003056057440805912656) (lf 13355786375)) (node (lf 1433773) (lf 7896017190651223769104) (lf 1433773) (lf 1433773)) (node (lf 130305886871693) (lf 8265060184905422045248) (lf 130305886871693) (lf 130305886871693)) (node (lf 8855504637150434525356) (lf 9003056017858387312648) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11745222791) (lf 774708756574732316) (lf 11745222791) (lf 11745222791)) (node (lf 93696104703966975552176150) (lf 783712102706954268) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839167571) (lf 1130511267736879112) (lf 5839167571) (lf 5839167571)) (node (lf 16443539636) (lf 9002839851673342902292) (lf 16443539636) (lf 16443539636))) (node (node (lf 172041) (lf 1080962877555081268) (lf 172041) (lf 172041)) (node (lf 12685058221) (lf 7896026213243641315372) (lf 12685058221) (lf 12685058221)) (node (lf 680011) (lf 140749836845083) (lf 680011) (lf 680011)) (node (lf 141304291786976) (lf 7674674287159932289060) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 12282290311) (lf 10939760724) (lf 12282290311) (lf 12282290311)) (node (lf 48933703852103) (lf 9371954891426951331886) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564549) (lf 7231790284410349322248) (lf 7852564549) (lf 7852564549)) (node (lf 3473729) (lf 8781713129760258621496) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597573) (lf 3539277) (lf 9076734940747651481668) (lf 1597573)) (node (lf 1400875) (lf 1144046255204073539) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 918833288352202804) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798663) (lf 1153011673687425032) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624254603) (lf 3441023) (lf 9076897090125446414440) (lf 13624254603)) (node (lf 12282405043) (lf 864770301614358544) (lf 12282405043) (lf 12282405043)) (node (lf 13624729743) (lf 8855355999663247949896) (lf 13624729743) (lf 13624729743)) (node (lf 62129856946257) (lf 8560036924712169029644) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14026940557) (lf 963859940924637212) (lf 14026940557) (lf 14026940557)) (node (lf 466999) (lf 7379562406379015110684) (lf 466999) (lf 466999)) (node (lf 103367511432038939215052822) (lf 1130504671069667342) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1112522164304265398) (lf 8560262109091584475156) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 120958896808084) (lf 105564055699520) (lf 120958896808084) (lf 120958896808084)) (node (lf 4362592313) (lf 1080958476085788716) (lf 4362592313) (lf 4362592313)) (node (lf 8389369885) (lf 140754334302278) (lf 8389369885) (lf 8389369885)) (node (lf 3326217) (lf 1153022670817132582) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 1153056757691367492) (lf 2483134469)) (node (lf 11611234445) (lf 9371648630159615164432) (lf 11611234445) (lf 11611234445)) (node (lf 128107668906121) (lf 8855301946572114755638) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282160193960349040712) (lf 7969876220142187741192) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112709673787525) (lf 819734301515366416) (lf 112709673787525) (lf 112709673787525)) (node (lf 93091568025198314593337364) (lf 1080943082922999824) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750363153) (lf 8265105227498765598796) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175177937) (lf 8707800028486463782924) (lf 16175177937) (lf 16175177937))) (node (node (lf 99516339626131) (lf 900827139401121836) (lf 99516339626131) (lf 99516339626131)) (node (lf 516123) (lf 7896125283639350624284) (lf 516123) (lf 516123)) (node (lf 1777753) (lf 1130494776941264932) (lf 1777753) (lf 1777753)) (node (lf 1693417238545760312) (lf 1153012774138593302) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 794689) (lf 918844288233209928) (lf 794689) (lf 794689)) (node (lf 1613893) (lf 7379517380278345973806) (lf 1613893) (lf 1613893)) (node (lf 1153045214430691536) (lf 1130534363923857512) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3227943) (lf 7674728341350577111096) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 3228009) (lf 1153049061244076102) (lf 1105927)) (node (lf 61026049777679) (lf 7379481334988652527632) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710789) (lf 9371954895824997842998) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792478765) (lf 8707800026287440527368) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1215980696489771014) (lf 1008895936393117712) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 9002839869819446395028) (lf 7084324429206577840156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16174948497) (lf 9372026976508780085344) (lf 16174948497) (lf 16174948497)) (node (lf 68727329415253) (lf 7969669061156398088212) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118209782145159) (lf 95668451377198) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575917) (lf 1080949680798302236) (lf 4362575917) (lf 4362575917)) (node (lf 123159866687688) (lf 1130537658029604902) (lf 123159866687688) (lf 123159866687688)) (node (lf 14093884496544902398014) (lf 1153035863883120662) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12148056197) (lf 1008918479804039244) (lf 12148056197) (lf 12148056197)) (node (lf 98531217821732469624815622) (lf 8855337970971087274030) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925315) (lf 1130538762775740532) (lf 1925315) (lf 1925315)) (node (lf 3359031) (lf 9076734934150581715000) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3424633) (lf 9076861048134287851600) (lf 11208417415)) (node (lf 1433745) (lf 9371756716550672252944) (lf 1433745) (lf 1433745)) (node (lf 130306960629957) (lf 963875879145603136) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 9076861008551869251592) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 783712101566103580) (lf 1140973581) (lf 1140973581)) (node (lf 101717107859607) (lf 783712105391308828) (lf 101717107859607) (lf 101717107859607)) (node (lf 1089988771729391762) (lf 972852292208517128) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896951) (lf 7674728321559367811092) (lf 7986896951) (lf 7986896951))) (node (node (lf 5972860937) (lf 864791194952532022) (lf 5972860937) (lf 5972860937)) (node (lf 4362592311) (lf 7379562415175108132908) (lf 4362592311) (lf 4362592311)) (node (lf 1810635) (lf 1130517868833275972) (lf 1810635) (lf 1810635)) (node (lf 1157564758318907584) (lf 8560172045895129923620) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1515687) (lf 1008923977362178134) (lf 1515687) (lf 1515687)) (node (lf 48933166964745) (lf 8855256909476329340980) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443580645) (lf 8559955857719852957704) (lf 16443580645) (lf 16443580645)) (node (lf 3195205) (lf 9003083065844430651448) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 9002983993249698086980) (lf 1597575)) (node (lf 11611234443) (lf 6346382602065745772560) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 98964368687156) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 1153012773199069192) (lf 16577798375) (lf 16577798375))) (node (node (lf 909820592747806859) (lf 734172510832263184) (lf 1153052362329145452) (lf 909820592747806859)) (node (lf 16308920467) (lf 8265042144118633463824) (lf 16308920467) (lf 16308920467)) (node (lf 114362766901390) (lf 109959484964936) (lf 114362766901390) (lf 114362766901390)) (node (lf 1657386792662138960) (lf 7969822179145682452492) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10134659219) (lf 1008913529384468508) (lf 10134659219) (lf 10134659219)) (node (lf 532537) (lf 8265006121918684200988) (lf 532537) (lf 532537)) (node (lf 119311441748119) (lf 1130531059751780372) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986913369) (lf 8707908119275567382548) (lf 7986913369) (lf 7986913369))) (node (node (lf 12751913102) (lf 1008911880586788928) (lf 12751913102) (lf 12751913102)) (node (lf 12953559225) (lf 1008900882853265452) (lf 12953559225) (lf 12953559225)) (node (lf 123160135041180) (lf 1130537660848177232) (lf 123160135041180) (lf 123160135041180)) (node (lf 3391763) (lf 7674737338654227218470) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 8781587036667273412678) (lf 4630814725)) (node (lf 12684992677) (lf 7084324422609508073488) (lf 12684992677) (lf 12684992677)) (node (lf 8560262138234951729288) (lf 7896107283534492270646) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241481) (lf 9076680864566774104072) (lf 15638241481) (lf 15638241481))) (node (node (lf 95118293049477) (lf 878307490117713936) (lf 95118293049477) (lf 95118293049477)) (node (lf 99517816152213) (lf 8855401004873196158992) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396716465226405969936) (lf 9371954907919625748556) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17248952529) (lf 8707836057283482812428) (lf 17248952529) (lf 17248952529))) (node (node (lf 98966516703378) (lf 963864884029186092) (lf 98966516703378) (lf 98966516703378)) (node (lf 1548467) (lf 963856087936303132) (lf 1548467) (lf 1548467)) (node (lf 5973401685) (lf 1130531060825522212) (lf 5973401685) (lf 5973401685)) (node (lf 2089211) (lf 7674728322658879438870) (lf 2089211) (lf 2089211))) (node (node (lf 417827) (lf 1008916274136809539) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 8855256906177794457646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140752589619408) (lf 1130534364192292972) (lf 140752589619408) (lf 140752589619408)) (node (lf 3391789) (lf 9002893914660080746552) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764803079) (lf 3244397) (lf 1153056757825585222) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 8264925050528321617936) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551661581) (lf 900825484228100160) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 1153035862943596552) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9731956871) (lf 1080943082922860560) (lf 9731956871) (lf 9731956871)) (node (lf 31339772698647) (lf 7895981168451274506268) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709085556881) (lf 138004682096667) (lf 123709085556881) (lf 123709085556881)) (node (lf 7852564533) (lf 7674584206371291693076) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825393685) (lf 900827139937992756) (lf 3825393685) (lf 3825393685)) (node (lf 4094074909) (lf 8264925065921484406828) (lf 4094074909) (lf 4094074909)) (node (lf 15034163400) (lf 1130512370469748792) (lf 15034163400) (lf 15034163400)) (node (lf 141304358887615) (lf 9076843001849941131286) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 125906229502117) (lf 112161125793868) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909063) (lf 8265060175009817395246) (lf 15503909063) (lf 15503909063)) (node (lf 8929278100447367282850) (lf 7305541231908302716936) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359035) (lf 9002983986652628320312) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4899020807) (lf 3187075) (lf 9003056061838852423768) (lf 4899020807)) (node (lf 1417361) (lf 819734302656217104) (lf 1417361) (lf 1417361)) (node (lf 8117504253868195217548) (lf 1144019866924777536) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503584177088541573222) (lf 1153055654153191432) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1140957193) (lf 819740898585133084) (lf 1140957193) (lf 1140957193)) (node (lf 135801968320663) (lf 810733700471226396) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726248130400632900) (lf 1130534357481406472) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986667575) (lf 7674737328758622568468) (lf 7986667575) (lf 7986667575))) (node (node (lf 729145) (lf 1008906378532118582) (lf 729145) (lf 729145)) (node (lf 8523341879) (lf 8265006130714777223212) (lf 8523341879) (lf 8523341879)) (node (lf 2056395) (lf 1130533261996294212) (lf 2056395) (lf 2056395)) (node (lf 3219847) (lf 7969930278730879074340) (lf 3219847) (lf 3219847))) (node (node (lf 15637880999) (lf 1144031961552699459) (lf 15637880999) (lf 15637880999)) (node (lf 44535120437257) (lf 7896071253637961613364) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 6124994647185017716744) (lf 15906676933) (lf 15906676933)) (node (lf 3162439) (lf 1153056756886061112) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 548871) (lf 3408201) (lf 9002902928456405270596) (lf 548871)) (node (lf 12416491657) (lf 123153624596547) (lf 12416491657) (lf 12416491657)) (node (lf 48933703852041) (lf 900818887158333492) (lf 48933703852041) (lf 48933703852041)) (node (lf 9003074085041038983332) (lf 8707538817509052563464) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13490004101) (lf 3441021) (lf 1153051261475323992) (lf 13490004101)) (node (lf 1974417) (lf 9371765723749927010320) (lf 1974417) (lf 1974417)) (node (lf 14027415751) (lf 8855446067257749012544) (lf 14027415751) (lf 14027415751)) (node (lf 16175194287) (lf 7674512144379207122956) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956877) (lf 900827138327379996) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651826838) (lf 7379517370382741323804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 1130494775330652172) (lf 1761367) (lf 1761367)) (node (lf 140204310421687) (lf 9076689878363098628116) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 221195) (lf 107214598537270) (lf 221195) (lf 221195)) (node (lf 12819292335) (lf 8855337969871575646252) (lf 12819292335) (lf 12819292335)) (node (lf 8389402717) (lf 972886377069330459) (lf 8389402717) (lf 8389402717)) (node (lf 3514795) (lf 1153035864822644772) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3539285) (lf 9076843027138708570180) (lf 1597587)) (node (lf 1417261) (lf 7379400270195359711248) (lf 1417261) (lf 1417261)) (node (lf 119311039013061) (lf 1080962874937835572) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911015) (lf 8560117987306438590472) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217805837) (lf 878296495001272336) (lf 42334217805837) (lf 42334217805837)) (node (lf 29140480991253) (lf 7896125277042280857616) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395977) (lf 9371954905720602493000) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363561) (lf 1153022669072302092) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161436819) (lf 85770229014556) (lf 14161436819) (lf 14161436819)) (node (lf 105565532897460) (lf 900805693018800156) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804116164759) (lf 1130504671606538262) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852597337) (lf 9076861015148939018260) (lf 7852597337) (lf 7852597337))) (node (node (lf 237585) (lf 105564056027200) (lf 237585) (lf 237585)) (node (lf 581699) (lf 7379508373079091216430) (lf 581699) (lf 581699)) (node (lf 6510338129) (lf 1062968267570511960) (lf 6510338129) (lf 6510338129)) (node (lf 3178789) (lf 9076734924254977064998) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 8707836089169320017990) (lf 10000375941)) (node (lf 15906218125) (lf 8264916043329066860560) (lf 15906218125) (lf 15906218125)) (node (lf 1679563) (lf 9371864823832450269238) (lf 1679563) (lf 1679563)) (node (lf 109412288176133265261412394) (lf 8707754990291166740488) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7526974222789667537028) (lf 918813493921603600) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702591025301) (lf 9371954874934276915216) (lf 134702591025301) (lf 134702591025301)) (node (lf 16174948557) (lf 123153624596564) (lf 16174948557) (lf 16174948557)) (node (lf 16443662547) (lf 1153003977508569102) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838921751) (lf 1080971124496269356) (lf 5838921751) (lf 5838921751)) (node (lf 2056383) (lf 8265105201110486532124) (lf 2056383) (lf 2056383)) (node (lf 6510288981) (lf 140754334023716) (lf 6510288981) (lf 6510288981)) (node (lf 14020088513050675216444) (lf 7674737329858134196246) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1351717) (lf 109964250021960) (lf 1351717) (lf 1351717)) (node (lf 918844288368394372) (lf 7896071250339426730030) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876163) (lf 1130538762238869612) (lf 1876163) (lf 1876163)) (node (lf 3408175) (lf 9002902921859335503928) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4765048839) (lf 3408241) (lf 9076770976141740277840) (lf 4765048839)) (node (lf 16040452263) (lf 7379508356586416799760) (lf 16040452263) (lf 16040452263)) (node (lf 114912724082885) (lf 9371846814931498893376) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057627309) (lf 1153040260990173192) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11745222795) (lf 1144003925214478352) (lf 11745222795) (lf 11745222795)) (node (lf 65424633159703) (lf 7084333436405832597532) (lf 65424633159703) (lf 65424633159703)) (node (lf 132506252353681) (lf 1130494775062216712) (lf 132506252353681) (lf 132506252353681)) (node (lf 16443654324) (lf 7969822183543728963604) (lf 16443654324) (lf 16443654324))) (node (node (lf 3825393673) (lf 963869282075697204) (lf 3825393673) (lf 3825393673)) (node (lf 12953559221) (lf 810742499248603180) (lf 12953559221) (lf 12953559221)) (node (lf 778323) (lf 1130534360702631992) (lf 778323) (lf 778323)) (node (lf 141304358904001) (lf 1153055655092715542) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 10847144907794593103878) (lf 123151745450051) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964805) (lf 9371909855430677545006) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258149) (lf 1152999579059339272) (lf 7047258149) (lf 7047258149)) (node (lf 3375425) (lf 9003056044246666379320) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3440973) (lf 8560226106682844512324) (lf 1138821)) (node (lf 1908873) (lf 131952335093872) (lf 1908873) (lf 1908873)) (node (lf 99135164195684672269221896) (lf 918833285667848244) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 7969732104954111623176) (lf 7047274535) (lf 7047274535))) (node (node (lf 80396297311661228071944203) (lf 3359103) (lf 9003074085033454960744) (lf 80396297311661228071944203)) (node (lf 3691421747) (lf 7896071233846752313360) (lf 3691421747) (lf 3691421747)) (node (lf 14027382927) (lf 9372026958916594040896) (lf 14027382927) (lf 14027382927)) (node (lf 9372026984762366017710) (lf 9002677717688710758412) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14026940559) (lf 89620667334684) (lf 14026940559) (lf 14026940559)) (node (lf 3825655861) (lf 8264961085922410414108) (lf 3825655861) (lf 3825655861)) (node (lf 103366625961301253300994070) (lf 1130533258238197772) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144050111280365782) (lf 8707800032884510294036) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 121506572181645) (lf 918839888039215168) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325167) (lf 8265060173910305767468) (lf 17114325167) (lf 17114325167)) (node (lf 6241820701) (lf 1130534361642156102) (lf 6241820701) (lf 6241820701)) (node (lf 3211529) (lf 7674674288259443916838) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3473751) (lf 1153051260133146692) (lf 1409359877)) (node (lf 11068532865973856059428) (lf 8264843985735028801552) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595131529) (lf 864791189650931766) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 1153022668803866632) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293049483) (lf 810737552788455440) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864341) (lf 9371864802941729341456) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395921) (lf 1008918473160163404) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194321) (lf 7969885229540465754124) (lf 16175194321) (lf 16175194321))) (node (node (lf 5704491029) (lf 1144021518205829148) (lf 5704491029) (lf 5704491029)) (node (lf 499739) (lf 900805695703154716) (lf 499739) (lf 499739)) (node (lf 1108004270019068054) (lf 1130537656955863062) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1693418338862825560) (lf 7674584207470803320854) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 6509797393) (lf 1144019869408149568) (lf 6509797393) (lf 6509797393)) (node (lf 1630403) (lf 8855247898978539700270) (lf 1630403) (lf 1630403)) (node (lf 141302345474265) (lf 140751984590875) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326245) (lf 1153051258119880742) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 8707908146763358076998) (lf 13221666949)) (node (lf 25841409253391) (lf 6641611572038928285712) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663115) (lf 8265105215404137693238) (lf 1663115) (lf 1663115)) (node (lf 1941613) (lf 1153030365385375752) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980976582788) (lf 107212048072720) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 6936804533563976614036) (lf 6420241642551826022428) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027399313) (lf 1008923972597448790) (lf 14027399313) (lf 14027399313)) (node (lf 9224480056519836713138) (lf 9076734911060837531662) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159239) (lf 864786796906020910) (lf 12282159239) (lf 12282159239)) (node (lf 1126004373065187498) (lf 8855446047466539712540) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 794713) (lf 1130531060959739942) (lf 794713) (lf 794713)) (node (lf 69826975227967) (lf 7969930271034297679894) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10773348927598900822020) (lf 963882476215304259) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 9371810776238875213870) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 1130537662861443182) (lf 1892547) (lf 1892547)) (node (lf 3391797) (lf 8707800052675719594040) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134610055) (lf 3252619) (lf 9076843033735778336848) (lf 10134610055)) (node (lf 12953444525) (lf 8264952072126085890064) (lf 12953444525) (lf 12953444525)) (node (lf 130306155323589) (lf 8855355995265201438784) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080994218401956012) (lf 9076842994153359736840) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1433743) (lf 774704902311346204) (lf 1433743) (lf 1433743)) (node (lf 93696104730989123407757334) (lf 7895990175650529263644) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16309215443) (lf 891787497707888648) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 9076626827968315326484) (lf 2023543) (lf 2023543))) (node (node (lf 466965) (lf 1080962874132160564) (lf 466965) (lf 466965)) (node (lf 12685058205) (lf 8264961094718503436332) (lf 12685058205) (lf 12685058205)) (node (lf 679963) (lf 140754334187576) (lf 679963) (lf 679963)) (node (lf 141304291786944) (lf 1153022670682914852) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 8486322024707295297670) (lf 8322187331) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 1144009971320455214) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564517) (lf 7305577260705321746440) (lf 7852564517) (lf 7852564517)) (node (lf 3522881) (lf 9003074058645175894072) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 1153035866970128452) (lf 1138823)) (node (lf 3154485291) (lf 139648916504700) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 9371864822732938641460) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798631) (lf 6789149491433807593480) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476787339) (lf 3473791) (lf 1153055660595642472) (lf 11476787339)) (node (lf 12148170899) (lf 9371810759746200797200) (lf 12148170899) (lf 12148170899)) (node (lf 16040681615) (lf 9371864833728054919240) (lf 16040681615) (lf 16040681615)) (node (lf 62129856913489) (lf 7231952416195958210572) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14026940553) (lf 963856087936163868) (lf 14026940553) (lf 14026940553)) (node (lf 4362543157) (lf 7527136358968959959068) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038389123694614) (lf 1130531059349127182) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1144050110474928310) (lf 8707836061681529323540) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 120958896808076) (lf 105558753960000) (lf 120958896808076) (lf 120958896808076)) (node (lf 1441187619047702584) (lf 8265105209906579554348) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305037) (lf 1130522267685158992) (lf 15101305037) (lf 15101305037)) (node (lf 3457291) (lf 7674728331454972461094) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 7969930297422576746566) (lf 4630618117)) (node (lf 15906218155) (lf 6420241635954756255760) (lf 15906218155) (lf 15906218155)) (node (lf 8560262142083443769540) (lf 864791192335286326) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175145191) (lf 8560172030501967134728) (lf 16175145191) (lf 16175145191))) (node (node (lf 95118293082253) (lf 878301992559493136) (lf 95118293082253) (lf 95118293082253)) (node (lf 101716973740197) (lf 79173159387152) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843385361) (lf 9371909871923351961676) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419314385) (lf 8781587004781436207116) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 99516339626117) (lf 918828892922937388) (lf 99516339626117) (lf 99516339626117)) (node (lf 417835) (lf 8855355975473992138780) (lf 417835) (lf 417835)) (node (lf 53332287348821) (lf 1130504672546062372) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056315) (lf 7674674279463350894614) (lf 2056315) (lf 2056315))) (node (node (lf 6510092305) (lf 109956800512067) (lf 6510092305) (lf 6510092305)) (node (lf 46734412161093) (lf 819750795330633774) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709823844560) (lf 1130537662458789992) (lf 123709823844560) (lf 123709823844560)) (node (lf 3309863) (lf 7969876246530466807864) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006706695) (lf 3309929) (lf 9076861042636729712710) (lf 1006706695)) (node (lf 11142112669538808283150) (lf 7527055287578597376016) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162629) (lf 1080963974449463350) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930637) (lf 8781587002582412951560) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9961448974183116652550) (lf 1008885487811190800) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857884217955877012) (lf 7379472334386467536924) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085556937) (lf 1144037459111149664) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389566565) (lf 8559964871516177481748) (lf 8389566565) (lf 8389566565))) (node (node (lf 963870385950048390) (lf 95665833664558) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575901) (lf 9372026939125384740892) (lf 4362575901) (lf 4362575901)) (node (lf 15034163414) (lf 1130538757541249062) (lf 15034163414) (lf 15034163414)) (node (lf 14093884496544365527102) (lf 8560262110191096102934) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15369412773) (lf 1080976071694614604) (lf 15369412773) (lf 15369412773)) (node (lf 12027736550504384708614) (lf 900815591307804718) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925283) (lf 140754334679156) (lf 1925283) (lf 1925283)) (node (lf 3408183) (lf 1153035866164822072) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 1153051260938453072) (lf 13355901063)) (node (lf 1974447) (lf 7084369458605781860368) (lf 1974447) (lf 1974447)) (node (lf 121509793800333) (lf 1008911876090396736) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856929839) (lf 1153051256106614792) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1140973577) (lf 878297595318222876) (lf 1140973577) (lf 1140973577)) (node (lf 135802102669479) (lf 7084360458003596869660) (lf 135802102669479) (lf 135802102669479)) (node (lf 46734814781461) (lf 1130522262853320712) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800679) (lf 7969876226739257507860) (lf 8523800679) (lf 8523800679))) (node (node (lf 5973155861) (lf 864791188510081078) (lf 5973155861) (lf 5973155861)) (node (lf 4362592303) (lf 7527136367765052981292) (lf 4362592303) (lf 4362592303)) (node (lf 2056413) (lf 972885277557686299) (lf 2056413) (lf 2056413)) (node (lf 141303352131776) (lf 1153029267752779812) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1368201) (lf 1080981565829988419) (lf 1368201) (lf 1368201)) (node (lf 57729259986953) (lf 7379562419573154644020) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 8707529810309797806088) (lf 15638241477) (lf 15638241477)) (node (lf 3227973) (lf 1153052358839484472) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204363) (lf 3391829) (lf 9076770969544670511172) (lf 1204363)) (node (lf 15772000427) (lf 6420169578360718196752) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 8855401024664405458996) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 7231952413996934955016) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 702640711203520528) (lf 9076897092324469669996) (lf 1155085)) (node (lf 8929043885775664726162) (lf 8855337954478412857360) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130855844003982) (lf 8265105225299742343240) (lf 130855844003982) (lf 130855844003982)) (node (lf 1657386792527921232) (lf 8560117989505461846028) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 12013707411) (lf 1080953531236483100) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719541) (lf 8855301932278463594524) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415303) (lf 1130537656821645332) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986913337) (lf 9003056024455457079316) (lf 7986913337) (lf 7986913337))) (node (node (lf 1228942) (lf 1008911876090257472) (lf 1228942) (lf 1228942)) (node (lf 17248559293) (lf 9371954890327439704108) (lf 17248559293) (lf 17248559293)) (node (lf 6510338135) (lf 1130538760359821392) (lf 6510338135) (lf 6510338135)) (node (lf 3424537) (lf 1153030367398641702) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 9002947965552190685254) (lf 9463472261)) (node (lf 11611185293) (lf 7379472327789397770256) (lf 11611185293) (lf 11611185293)) (node (lf 8560262142083443769480) (lf 8265042165009354391606) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175145161) (lf 1153029265873731592) (lf 16175145161) (lf 16175145161))) (node (node (lf 112710479093893) (lf 900809545336029200) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322573461) (lf 963849493416689680) (lf 134702322573461) (lf 134702322573461)) (node (lf 12396716473473078755344) (lf 9372026965513663807564) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 9445818464107210014928) (lf 9003074034455920082956) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 98966046916740) (lf 1008900885470511148) (lf 98966046916740) (lf 98966046916740)) (node (lf 1548459) (lf 1008892084881096732) (lf 1548459) (lf 1548459)) (node (lf 6510288983) (lf 1130533259848810532) (lf 6510288983) (lf 6510288983)) (node (lf 2056435) (lf 7969876227838769135638) (lf 2056435) (lf 2056435))) (node (node (lf 1351843) (lf 1008916280780783688) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 9371765740242601426990) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 1099008059705819244) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457325) (lf 1153029269094957112) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617368583) (lf 3162479) (lf 8560262142076933308496) (lf 2617368583)) (node (lf 11142328850567594819598) (lf 8855220860888101011472) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827939109294114947140) (lf 7896107289032050409536) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016382146554406048989228) (lf 8560262102494514708488) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9731956871) (lf 1080971122617221136) (lf 9731956871) (lf 9731956871)) (node (lf 65424767508519) (lf 8264916049926136627228) (lf 65424767508519) (lf 65424767508519)) (node (lf 132505178579089) (lf 1130480481410842632) (lf 132505178579089) (lf 132505178579089)) (node (lf 7852433461) (lf 8560027921910960783380) (lf 7852433461) (lf 7852433461))) (node (node (lf 5972877333) (lf 918833285130903604) (lf 5972877333) (lf 5972877333)) (node (lf 8389107765) (lf 7084360466799689891884) (lf 8389107765) (lf 8389107765)) (node (lf 778333) (lf 1130517868027969592) (lf 778333) (lf 778333)) (node (lf 1153061709118619838) (lf 1153049058022850582) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 8412526040113556504708) (lf 112158508154947) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430036103) (lf 9371864819434403758126) (lf 14430036103) (lf 14430036103)) (node (lf 1876069) (lf 8559919828922833928200) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 9076770962947600744504) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1140924421) (lf 3219847) (lf 9076843038133824847960) (lf 1140924421)) (node (lf 1974445) (lf 7896026197850478526480) (lf 1974445) (lf 1974445)) (node (lf 8707800064226900869260) (lf 8265105220901695832128) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110621361578709332567834670) (lf 1153056753664835592) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 44531361882121) (lf 864780749122306076) (lf 44531361882121) (lf 44531361882121)) (node (lf 7010591510958326464662) (lf 8264952078723155656732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762089264516544363790356) (lf 1130537656016338952) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826975260727) (lf 7969885233938512265236) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5973155849) (lf 1008913531129298998) (lf 5973155849) (lf 5973155849)) (node (lf 8523341871) (lf 8855301941074556616748) (lf 8523341871) (lf 8523341871)) (node (lf 137453719142602) (lf 1130537660042870852) (lf 137453719142602) (lf 137453719142602)) (node (lf 3293443) (lf 8560226089090658467876) (lf 3293443) (lf 3293443))) (node (node (lf 15637733513) (lf 1080987066810892384) (lf 15637733513) (lf 15637733513)) (node (lf 57730333745221) (lf 8265006135112823734324) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676901) (lf 7231799291609604079624) (lf 15906676901) (lf 15906676901)) (node (lf 3211591) (lf 7674737355146901635140) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155659) (lf 3457353) (lf 9076689904751377694788) (lf 155659)) (node (lf 15637880997) (lf 123158389555296) (lf 15637880997) (lf 15637880997)) (node (lf 57729796874249) (lf 8265042163909842763828) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 1153003977105915912) (lf 1892455) (lf 1892455))) (node (node (lf 13490069641) (lf 3473789) (lf 9076897081329353392216) (lf 13490069641)) (node (lf 16174817425) (lf 7379562399781945344016) (lf 16174817425) (lf 16174817425)) (node (lf 16040730827) (lf 1008911877969543232) (lf 16040730827) (lf 16040730827)) (node (lf 17114718443) (lf 7969660049559096819724) (lf 17114718443) (lf 17114718443))) (node (node (lf 114908697059469) (lf 918823944650850332) (lf 114908697059469) (lf 114908697059469)) (node (lf 1515577) (lf 7527091322972686172188) (lf 1515577) (lf 1515577)) (node (lf 65426915254343) (lf 1130504670935449612) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310323415) (lf 1153030366190682132) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1286173) (lf 900825489529700416) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 900814491796176940) (lf 1564855) (lf 1564855)) (node (lf 6510321693) (lf 1130522267014070342) (lf 6510321693) (lf 6510321693)) (node (lf 3547567) (lf 9076861023945032040484) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 1153049061109858372) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 7526974222785304559632) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 9372026952319524274228) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781959) (lf 8707691939896383438856) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000833945388945089052676) (lf 783715955024183312) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64324987412517) (lf 8265060158517142978576) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843418185) (lf 1080973870054113352) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192074449) (lf 7969876222341210996748) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 945853788350218387) (lf 107212853706780) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 516157) (lf 7896107269240841109532) (lf 516157) (lf 516157)) (node (lf 135804116066455) (lf 1130512368188047382) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852597305) (lf 1153051256911921172) (lf 7852597305) (lf 7852597305))) (node (node (lf 532509) (lf 105561438314560) (lf 532509) (lf 532509)) (node (lf 614467) (lf 810743596075876398) (lf 614467) (lf 614467)) (node (lf 6510288977) (lf 1130533263338471512) (lf 6510288977) (lf 6510288977)) (node (lf 3195173) (lf 9002983976757023670310) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3162467) (lf 9002983994349209714758) (lf 11074117765)) (node (lf 130304812884133) (lf 8855211853688846254096) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 1080963973643927606) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 8781541966586139164680) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046280383705464964) (lf 918841536031588368) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915996881045) (lf 1080943083728535568) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027432081) (lf 131949717749844) (lf 14027432081) (lf 14027432081)) (node (lf 16443662515) (lf 7674584203072756809742) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159251) (lf 94568939749420) (lf 12282159251) (lf 12282159251)) (node (lf 1466539) (lf 8855401011470265925660) (lf 1466539) (lf 1466539)) (node (lf 5973385289) (lf 1130504672680280102) (lf 5973385289) (lf 5973385289)) (node (lf 14020088513050138345532) (lf 7969885235038023893014) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 55528894341157) (lf 1144024264971190339) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 8265006131814288850990) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 140753326931995) (lf 1876131) (lf 1876131)) (node (lf 3457327) (lf 1153030368606601272) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 1153040265822011472) (lf 9597689991)) (node (lf 16040452239) (lf 7527082309176361648144) (lf 16040452239) (lf 16040452239)) (node (lf 130305886871749) (lf 918839882737614912) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994218402152652) (lf 8707908112678497615880) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 11745222791) (lf 1143993478645571600) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855654) (lf 7379481341585722294300) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8855446076609772716176) (lf 1130504670667014152) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 134706416615604) (lf 8560117993903508357140) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 5972877321) (lf 1008905279020490804) (lf 5972877321) (lf 5972877321)) (node (lf 12953559213) (lf 7527091331768779194412) (lf 12953559213) (lf 12953559213)) (node (lf 778315) (lf 1130537659237564472) (lf 778315) (lf 778315)) (node (lf 141304358772929) (lf 1153056754604359702) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10847144912192639614982) (lf 123158389325908) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259987013) (lf 8855446057362144362542) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 5534689829625983565832) (lf 7315693637) (lf 7315693637)) (node (lf 3408193) (lf 9076843020541638803512) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 8707800059272789360708) (lf 1204357)) (node (lf 15637880969) (lf 131949717749827) (lf 15637880969) (lf 15637880969)) (node (lf 99135754527527676485861384) (lf 8265060178308352278580) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927751) (lf 8560027915313891016712) (lf 7449927751) (lf 7449927751))) (node (node (lf 9597722763) (lf 3383707) (lf 9076861061328427384936) (lf 9597722763)) (node (lf 3691405331) (lf 8265006115321614434320) (lf 3691405331) (lf 3691405331)) (node (lf 16040730767) (lf 1144019866925105216) (lf 16040730767) (lf 16040730767)) (node (lf 1974385) (lf 1153003977374351372) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 85767544659996) (lf 9731940489) (lf 9731940489)) (node (lf 4362543159) (lf 8855256896282189807644) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151126) (lf 1130537656284774412) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144050111280365750) (lf 9002947938064399990804) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 103364630315148) (lf 918839882200670272) (lf 103364630315148) (lf 103364630315148)) (node (lf 2089151) (lf 918828890305691692) (lf 2089151) (lf 2089151)) (node (lf 8389369933) (lf 1130537660177088582) (lf 8389369933) (lf 8389369933)) (node (lf 3227913) (lf 7969822193439333613606) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 1153052359644790852) (lf 2483101701)) (node (lf 11068532865973856059404) (lf 8855139796094808195088) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107668971721) (lf 7896071254737473241142) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 7305793433487435923464) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093899) (lf 810727102260609040) (lf 112710479093899) (lf 112710479093899)) (node (lf 33538661720085) (lf 963849490866536464) (lf 33538661720085) (lf 33538661720085)) (node (lf 62127843418129) (lf 1080976068271833164) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419347177) (lf 8560181039900245147660) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5704687637) (lf 810742501865848876) (lf 5704687637) (lf 5704687637)) (node (lf 516147) (lf 9371846795140289593372) (lf 516147) (lf 516147)) (node (lf 1108004270018969750) (lf 1130538756467507222) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1693418338862694456) (lf 1153011674626949142) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 532497) (lf 1144019866924638272) (lf 532497) (lf 532497)) (node (lf 1663171) (lf 9371756733043346669614) (lf 1663171) (lf 1663171)) (node (lf 141302345474257) (lf 140754334449752) (lf 141302345474257) (lf 141302345474257)) (node (lf 3162407) (lf 1153055656166457382) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 9003056051943247773766) (lf 13221798021)) (node (lf 61026049810471) (lf 6715398548333900709904) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 8855446061760190873654) (lf 1679437) (lf 1679437)) (node (lf 62129722712109) (lf 7969930263337716285448) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1171471) (lf 963849490866397200) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 6641602571436743295004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16175079633) (lf 9371954913417183887446) (lf 16175079633) (lf 16175079633)) (node (lf 2007157) (lf 9076861011850404134926) (lf 2007157) (lf 2007157))) (node (node (lf 14429642887) (lf 864786790463569966) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 1008892086760243228) (lf 1548349) (lf 1548349)) (node (lf 729161) (lf 1130533259983028262) (lf 729161) (lf 729161)) (node (lf 14093884496544902529118) (lf 8560226081394077073430) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88255274414894044026257412) (lf 1008918477656555596) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736550504451858498) (lf 900815588623450158) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892515) (lf 1130538762373087342) (lf 1892515) (lf 1892515)) (node (lf 3424565) (lf 8781587028970692018232) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208351879) (lf 3375481) (lf 1153049061915164752) (lf 11208351879)) (node (lf 16174669997) (lf 8855247882485865283600) (lf 16174669997) (lf 16174669997)) (node (lf 114912724033677) (lf 918839885421969472) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 1153049057083326472) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1187857) (lf 878296495806578716) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 8264925057125391384604) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134419) (lf 1130512367248523272) (lf 14430134419) (lf 14430134419)) (node (lf 8523800691) (lf 1153022669609173012) (lf 8523800691) (lf 8523800691))) (node (node (lf 729109) (lf 98966986260532) (lf 729109) (lf 729109)) (node (lf 12684992669) (lf 8855256905078282829868) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608356753915930) (lf 891820483057057819) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304291655872) (lf 7305793448880598712356) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1368229) (lf 139646433132611) (lf 1368229) (lf 1368229)) (node (lf 44535120453641) (lf 7084369478396991160372) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778560549) (lf 7674512142180183867400) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 9076861034940148318264) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 8560262135479863541828) (lf 1204359)) (node (lf 7181017131) (lf 139646433460291) (lf 7181017131) (lf 7181017131)) (node (lf 110514274869385) (lf 1008905279020630068) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 7305658325498614562824) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 3506559) (lf 1153056760107286632) (lf 13624270987)) (node (lf 16308936883) (lf 7527172381168909221904) (lf 16308936883) (lf 16308936883)) (node (lf 16040648847) (lf 1008916274136907848) (lf 16040648847) (lf 16040648847)) (node (lf 62129722695761) (lf 7305739392490930634764) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 936828446616682632) (lf 1008895937198424092) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362543157) (lf 864776895999770652) (lf 4362543157) (lf 4362543157)) (node (lf 119311441748167) (lf 1130493676355878932) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372058511608756486326) (lf 9002983966861419020308) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 990895282651824268) (lf 963875884313002048) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953575609) (lf 9371909854331165917228) (lf 12953575609) (lf 12953575609)) (node (lf 15101304989) (lf 1130531063778312272) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 8560172046994641551398) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483200005) (lf 3440987) (lf 8560226107782356140102) (lf 2483200005)) (node (lf 95119232770189) (lf 6641602564839673528336) (lf 95119232770189) (lf 95119232770189)) (node (lf 7969930299079227113608) (lf 9371810780636921724982) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257865) (lf 8707745983091911983112) (lf 15638257865) (lf 15638257865))) (node (node (lf 112710479126669) (lf 864780748316999696) (lf 112710479126669) (lf 112710479126669)) (node (lf 101716973740181) (lf 1143993478645710864) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192721) (lf 8855446073854818779212) (lf 62128917192721) (lf 62128917192721)) (node (lf 17248952553) (lf 9076734909961325903884) (lf 17248952553) (lf 17248952553))) (node (node (lf 810733704834072708) (lf 918841537910636588) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 94905178124558540946620442) (lf 918820094212669468) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 48934106603593) (lf 1130512369127571492) (lf 48934106603593) (lf 48934106603593)) (node (lf 1024123) (lf 1153022669743390742) (lf 1024123) (lf 1024123))) (node (node (lf 303139) (lf 109964249694280) (lf 303139) (lf 303139)) (node (lf 55531042086981) (lf 7896026214343152943150) (lf 55531042086981) (lf 55531042086981)) (node (lf 140752589652184) (lf 1130538761970434152) (lf 140752589652184) (lf 140752589652184)) (node (lf 3326247) (lf 8560172056890246201400) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543577607) (lf 3342697) (lf 1153051260267364422) (lf 1543577607)) (node (lf 11142328850567594852390) (lf 783705505637187600) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388872717) (lf 1144014369366966326) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930605) (lf 9002947931467330224136) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1215997189231337478) (lf 1008913528579162128) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 9002857885867424645268) (lf 7527046286976412385308) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132505178579145) (lf 1144046255204171888) (lf 132505178579145) (lf 132505178579145)) (node (lf 8389566549) (lf 8707538824106122330132) (lf 8389566549) (lf 8389566549))) (node (node (lf 188437) (lf 864790095440904244) (lf 188437) (lf 188437)) (node (lf 8389140541) (lf 1144000075715805212) (lf 8389140541) (lf 8389140541)) (node (lf 14564376776) (lf 140754334040102) (lf 14564376776) (lf 14564376776)) (node (lf 115457101795695841518534718) (lf 1153040261929697302) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15369281669) (lf 1080976068271767619) (lf 15369281669) (lf 15369281669)) (node (lf 14430052551) (lf 9371846805035894243374) (lf 14430052551) (lf 14430052551)) (node (lf 1990851) (lf 140754334695542) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 8560262128882793775160) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3473785) (lf 1153056758496673872) (lf 13356032135)) (node (lf 16174669969) (lf 7379517363785671557136) (lf 16174669969) (lf 16174669969)) (node (lf 130305886822541) (lf 1080969471202066496) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574767) (lf 1153052355618258952) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 44531361898505) (lf 810737553593761820) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802102669463) (lf 7379508363183486566428) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327403610181) (lf 1130531058946473992) (lf 64327403610181) (lf 64327403610181)) (node (lf 8523800663) (lf 8560172037099036901396) (lf 8523800663) (lf 8523800663))) (node (node (lf 466953) (lf 100061195821110) (lf 466953) (lf 466953)) (node (lf 8523358271) (lf 864785692092792876) (lf 8523358271) (lf 8523358271)) (node (lf 1728715) (lf 1130522266879852612) (lf 1728715) (lf 1728715)) (node (lf 3187075) (lf 7674737337554715590692) (lf 3187075) (lf 3187075))) (node (node (lf 1908903) (lf 117656066375747) (lf 1908903) (lf 1908903)) (node (lf 48933703852101) (lf 7527136372163099492404) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241445) (lf 9002677715489687502856) (lf 15638241445) (lf 15638241445)) (node (lf 3293509) (lf 9076897063737167347768) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335435) (lf 3424597) (lf 1153040265016705092) (lf 1335435)) (node (lf 11745452171) (lf 6641530507245635469328) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906183) (lf 8855446060660679245876) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257831) (lf 7305739390291907379208) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740957921293) (lf 878287698908119056) (lf 1153055660864077932) (lf 24740957921293)) (node (lf 1482805) (lf 900799098633388048) (lf 1482805) (lf 1482805)) (node (lf 130855843971214) (lf 8855401035659521736776) (lf 130855843971214) (lf 130855843971214)) (node (lf 132507192107241) (lf 8707691942095406694412) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161191059) (lf 1080949679992627228) (lf 14161191059) (lf 14161191059)) (node (lf 12416639157) (lf 864776898684125212) (lf 12416639157) (lf 12416639157)) (node (lf 119311441649815) (lf 1130538756333289492) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986815065) (lf 9076843000750429503508) (lf 7986815065) (lf 7986815065))) (node (node (lf 1556630) (lf 1008913531800387648) (lf 1556630) (lf 1556630)) (node (lf 17248559289) (lf 9372026947921477763116) (lf 17248559289) (lf 17248559289)) (node (lf 8523620447) (lf 140754334384208) (lf 8523620447) (lf 8523620447)) (node (lf 3522841) (lf 8560226090190170095654) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 9076734941847163109446) (lf 10000343173)) (node (lf 15906218149) (lf 7527046280379342618640) (lf 15906218149) (lf 15906218149)) (node (lf 8560262142083443753096) (lf 900819989354315830) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080992019110461640) (lf 7674737322161552801800) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112711552835717) (lf 900799095143686160) (lf 112711552835717) (lf 112711552835717)) (node (lf 103916265447573) (lf 9371909838938003128336) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716473473078722576) (lf 1144026463994871884) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7986896947) (lf 9076861010750892507148) (lf 7986896947) (lf 7986896947))) (node (node (lf 810733704834072708) (lf 1008900880973979692) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056381) (lf 1080949679992766492) (lf 2056381) (lf 2056381)) (node (lf 5973401673) (lf 1130534359360454692) (lf 5973401673) (lf 5973401673)) (node (lf 2056427) (lf 8560172038198548529174) (lf 2056427) (lf 2056427))) (node (node (lf 1368227) (lf 1080973869248479299) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 7379562416274619760686) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 1130537662727225452) (lf 1892581) (lf 1892581)) (node (lf 3506477) (lf 7674737348549831868472) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4764852231) (lf 3309935) (lf 8707836094666878156880) (lf 4764852231)) (node (lf 11745452199) (lf 783705508321542160) (lf 11745452199) (lf 11745452199)) (node (lf 100344237589254090412032012) (lf 8265042170506912530496) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016824868412175078228012) (lf 8707836055084459556872) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 11745239183) (lf 89619862355984) (lf 11745239183) (lf 11745239183)) (node (lf 30239992635415) (lf 8855211860285916020764) (lf 30239992635415) (lf 30239992635415)) (node (lf 132506252353737) (lf 1130481580922486792) (lf 132506252353737) (lf 132506252353737)) (node (lf 68727329169461) (lf 8560036929110215540756) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 188425) (lf 98966985932852) (lf 188425) (lf 188425)) (node (lf 4094009373) (lf 7527082324569524437036) (lf 4094009373) (lf 4094009373)) (node (lf 761939) (lf 1130522266074546232) (lf 761939) (lf 761939)) (node (lf 1153061709118554302) (lf 9076861016248450646038) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1368103) (lf 112163273277516) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 1008901980485746734) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726437) (lf 9076428662987640897544) (lf 7315726437) (lf 7315726437)) (node (lf 3473723) (lf 1153040264211398712) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4899086345) (lf 3375485) (lf 1153049062452035672) (lf 4899086345)) (node (lf 16174817453) (lf 8264961079325340647440) (lf 16174817453) (lf 16174817453)) (node (lf 8707854109071898132620) (lf 8855401031261475225664) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503521126143666995246) (lf 6124985642184786214924) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5435957261) (lf 864776894858919964) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 8855247889082935050268) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632852) (lf 1130538755527983112) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826975031351) (lf 8560181044298291658772) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10330573028832359645192) (lf 1080963977066709046) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 12953575607) (lf 864785694777147436) (lf 12953575607) (lf 12953575607)) (node (lf 1810525) (lf 1130538759554515012) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 8781587017975575740452) (lf 3350935) (lf 3350935))) (node (node (lf 1515685) (lf 1080987063388209219) (lf 1515685) (lf 1515685)) (node (lf 48933166948361) (lf 8855301945472603127860) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547845) (lf 7305586267904576503816) (lf 16443547845) (lf 16443547845)) (node (lf 3227975) (lf 7969885260326791331908) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p31099 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47a61048f6aa3b7476c3db51e790761ed28f2c5d10d19478e28d857ca3c3456c42751df8cd247762e886e0a3b71f8c40183d08f5f0eb420b87aea3b31b0c2ff85daa3af17fc77651d5875642ea19dc2e50675474e309850907a51e4641d8790860b189c03583de86070c0c1a08304a3a300f408191a0806f06dc01b433b83720cea8e7c155001e038404440d181a247363d991cb90da1e628e4c5d70b96471e28f83de8677183403081e685af13442da42d385ae0cec16951c587ae14a28e1c4cf0b7144361c6910c96bb470c600836116b9470e1ab835106a62d92375c44509351b9637585c30dc919c600e80af218119b633885c10cd947062db84310b7146fe39b858f0146450432d822f237b221c3dec8690f7946ee36c86dd18f11f063f787c091031b643a18881110e220c43488650f7a1a6407f822ea373085412d51b78c0607728dac25b1102220c3e251b38c8e1a328d8c08f018546be19c81a0a35b051c09082d5064907b61c3838b03d946ae2df85c10d193f3e7e58fcf0d223f32049c0c70126126a8d4c381034142d612d87392169215e3f188568f4f06e41e887fd100221f441d87a70f6a073418681e6a34f1ddc42741cb836e00cc11481caa34b1b0c8c451a3823604f28d0c08f018d467e39d876ea33b023c0d047158d861b9a388c7110b961c528cdc1bf233318a40f651978b2a16d28cac5b5232715cc24c5191875616541e5518f8236067a8c6c5970b691f8619b87ef0fc1462e17488930faf21d43eb51898c421d643875187875617fc1e550d9a1b215f2887c38b221d4616387870d05f614aa0a0c1b1028145be04780c48437070410d8026a10f016c8b747fb85ba079a3bbc7770ff60f427fbc61707a30e941e843c387560f0a7eecff70e4e1c947ee4ff79fee1cac8434eb782023ada8c1c3a500ca0f4a8c0c293069945fe38e871b1fad45f60268138a2f742dc3c55179823e04e28bbc1230a3613ca233c3ef08cd45d639d857ca2e745cc53886d714d145ce36c86dd156945c643e878c90f742dc427446788ce21ec0404815a2b620528b7c3a507a202043fd887b90f61e2a446c88d111e206a8b6c40707da33ba8b5c2790ed934766b382a91a3945a627d9167910a207e43a881ea2a303a407180269ddb0eac21587af80860f22239c5db0e7a1b242be4467874a06e43d787fb03ce1bec1e942358bf21a84333823508e6119c8a8475b885218fa235c04d079108d62fc86a10cd211ac39d875b048608d41a686c78d8e1b82751cea303123bb287dc313063630a20e7c1b721f6073a8b2c3750729458e44288738e5e1e063c08872a2c30d5c3a1515f8b0a1d021ddc3a307750f3e1d283cea2bb1e948adc87b0ff545660d89157834a2bba8aac1b703951d0e39b8742a2a701a404447418e6e1d028a4c73706ba1d0a235d1490d4217e433386a10ed616b488d85f908d6454637086c58e7a1b128a4c6a10bf2199c8a8876b0b2a45228a8c6a10bf219a4122875b0e7617e435086670cd2452c363914d0b2a1dd41b382350699453e1d185e307f20eea8a6c44508f5452e2fc86e0a29316d43b546c58d8a15f201bc2a90bca00dc0e65147823604e2066c38f0ebd0326064800d0199451639d870b0eb9450e39c86f70e9d45061b0865b0e8d42b62c78655215944fe39d8767227b0e0c3af4141834a06bc58d413b8276003c0a0477b809a0f123bcc0090ef61de289dd0a910791e7643a879ca2730e343b051378bea0f0a89ac5e503951eb61d687aca26714741ef51318c4e1b0c17b8712a25f0a4c17f512d809a04f2895d12b1f923f2c38f8fd2a25744ac82e872320d944ae395872120c944a608d81548ec31cec3b05127875606f4027802690bb21ec42e5125890a148c2be51238c06013c1e347f790761fda890c87d0f4d447e3618712a23b0a7c19247ad8a3e10641ef477f8efe1eb288dc595088a130c23d45878b26161c5cd51198e7607b431286290ec1445e0df81eca22b13542da51138b2e1e82888c5d10dc5443e07681a0a21b1cec345875ea21706fc31581eca213165426a847a90b721b442d51078d861b82882c87d0fe5209e44788268f77220c3dd5103904e223c43f482f908a20ba880c78110551f6641788450fb143fe2cc90fd86d2065287dc7f710761eaa852c599214943e63f9887d10a143de36c835d0e8943d6323866890cf219c34c50f38f9e21d444250f18c3618fa877c5bf0e1d43b63c28888a1d7188438750e98d36219e446888f10c51e0e3c18866a19f0d7c86750e7a15221fa86fc35b21bd439605e8194a1c707040e1834ca1c311242be50bd8e6e42f23c4c7890fa60ba286fc7370b261b643a250dda1920e5286dc35706a62e1a86cc123033d1f3644187cca1af0ebc1d8857ca1ab14e427584fea1a713ac28750d18cae08ba867c5930cae1d1a866c35706aa2cb2865c737062e1b641ca8743219342ac3f350c789d215f2862c4f30af9430e0d381af144943060ca819106da04f285fc37506e62eca85ec5930e8942ee2ff83c8a1731e9485bc87b0f5d1fb644c83950f0f1e1c3f648478eee211c2de50b58eaa22543e3c8690f8d42ce12d88630f87223c3e150b18236009a857c1d3042142b634c874710ca42ae4418880a153223c44650a786760bfa852c0c10f430dbc0ca47858f0a1e82225c44b0931) (ReplayFast.packedGroup 6 0x220c3be411991060462405c88310151b0644786c08c8b223c32247c9911e1f223e9c88f0fa51f7e4368818852321f4148479790fa1e5a360c86b0d81191642c86448b7b21342de47dd909616f22b7c8370add1f26419856e8f3720e42b74795906a15ba19bc7df066d1df63ee833685231f2414841198f360462046c795011900263be8008a26f17e48ef51318ba219a2891c05f2415442e03a91c8a18b01948fb4305875a0c120f6c1bf03d942f60de91b6839717a40e54ff7876245da7c1c0651fed1dee1d5877a9f031cec89e4f7b875644da3d6c0750f591b3639e86cc84470704111475d8e761d723afc73b0ebd07760de81dc878b0eac1e243cb87560f2a1efc3ad07bd0a760e1829c89e70ec42794f7786c642f21e3c3ab078d1e6631387989ee30e248a240cd8e7603327b5c07722153da61d591229c1711bc1e34d39868e0d0c17f43bd94661be451041fd83fa3ddc7b880651a723da20fece0b077a07f44308f7a877b0ef42108f7b03fb382c0fe872b0e3e1c947b58f831f02149c89842bd857a0d32705ce0b243d3cb62b9849c9c170ef40fc90c503fa3dac7058f2d1ed23dac0fe80611ee20ef491b91db88420eb428e83049ee30ef40fe8f7723b60fc41f38f711ef5476e8ed90c51ed5476e0fe8f770c160c4c69c8f6923b647da7b8d1e91ee1469e2b9849a8f6f1f8c3db51898ae214a288fc11b228e009c05b8599089211fa862c20907793e16222847e9eff1884921487b90f618ca76dc64708953b1e30591a69c171cac7bd4d3983ea0ef240ed1e10c6519c622284988793166433843bd9c1607f41de84011ee20eac2048f7b07ea3ddc1f08d39103a01343bd83c90b8616fc2ff8f811d8e147491a4ec7a18a154a40ece0b03fa0ef42048f7b07ea3ddc1f0881d10c3147c2ab481d9c163b6c0ac8f2c8fe7220c40e43bd877a21848fa8f7b247a382a1ded22510c214148fa8f7b1c1607f47bb83a50c16016c1e987fd10fa1fcc3928f8102e63b6c0fe871f1f0648247b885e30062152c1de4861a44a47d47bd8e0b03fa1c7c3928f831f023e1436192271ed2183402c81671e5a0bdc88f91890c4e3dfc7bb91ef1d8e01b443052278c520bd488f5225a3ea48ec7bd46c58d8a15f409184f2a407479438651f59c16480c8fa851f244948360dc825303c9480e9068e0b03fa489c7c187191f02480c16286e4a44f47d49178f2d00ea483470582f72461485e1d183bc83cf06e40f352058372183490b51f59c163ddc02d920d03fa182c1d291f50a0a0f4c400883b0f6a489c2908f830e323e047c2839f03e63da40dc81e705b2481419251f5a41a491479691f51f06382c0fe862f0e323e040b58edb058a046c2ab912d087149168fa8f831eee4834705805b23a607cc7b451f59eee483491382f70e2247d490682f71c16016c0fe860b1efe07cc7b491ef1d8e01b491851ef8372482c12991eea4871d64386524181e202028ccc073037e0bec8cc523f8c160f4291ec1671e5a149c91e81fca47748ec0fe4861a252218291ec71f1f0503960728026a4771cac7b550c58b2a0f7c00b8445218948e6285882b8ade20ac43a8836a46f1c847c152358e323e0a919c06d0341482636185ff241148c60aa811b240548be0af8e0aa40f191c33348578f26215c31951fd8d1644e27bec595245d07f60fe820b1ef9471e03a91c690c305cc76d4799875a01d429383de83fb3df41068e0b10c207f403a922483fb3dac7058f7d10c207f43cc8f810e3a3e0c8998f7b07fe3dc490391fc8f3321840fe83e11efa18742f992070c7d035e3d9886d0f32035a917c4450af921867bb81fd1efa21849178f7b07e6083c705522f9efa083c7058f7d03fa0fa47b891f3240521867bb81fd1efa21847bd83f3245d21867be8861245f083470548619eee07f47be83e91ee247cc917467f8cfe1edc3f18860a3e717d48f9522f9ed605c476d522d875601241e4522b81b2009a910c7630b711f6e44787db066d47f630e91fc83fb3df40fe820b244148a61b582d4a44f382c912c15f1e59488e361870ca4434834034921ea41b4834705521985b647da907c03f011147b603291ed23ed07f69078e0b1efa07f490c820f1ed5486630e83ad08460f7c91085271f06471c90c5221841e487e79681611ed5487603287fb23db47b43db41fda41e382c7be820f03f948461d583c883fb3ddc7b581fd1ed24844219817b1ef548467b5806502c23cb40b6817b1db63dec08d921d23ee1fec16c92111f05487630b8065074a1edc3f1880307a614142ab521b86d2063a900c7f310fa019490052198e463dea907d20f1ef9485e16d81e6857f15dc29442b7857e0adc1a65215888a12723fdc1b90ff5471e30e83ad083e471a909c49523c5474e1d282e523a647dc8f3d1e7100147f62fa91fca42314840aa520f841648360bb8f6aa2670eb430d841f2265482e30783d0909321f442485bca4130b1437352078d6e3e12902c2c5240705ac76d52018ffa3fda8ffc1b900b21fee30a87faa3fb105431f51f3875647ca8fdd1dd0ccd45c68b887f2a3f306e430a82e503cd47ce02691f2a3ef06e430b81e6a3eb1d647c251f388520f228f8c2d90a0a1c4a8f7c80123ce07928f6c7e310063fda8f4d1d71f021c9c8f450bb871e067a120c00b003642ea119c24104660d328f5d1050ff9)) (q (ReplayFast.packedGroup 6 0x1e4c022927890070e7c14481f3049647647d5479380be39cc84c9263211e18243c98ecf100603d48434803879a49fc24f4793a132017c739805b24c6423c30483d124fa41cc047805f1ce6016c401879324fe02040bb815f02d606bc0d881791fde3d7c792908300da046c85085b1073e266c4cf8026a4ff017c739802f00623e1c815860308de0f2a93ec05f1ce6016c84c9263211e182434a924302020f442ee85e30ffe40ac3ef84bb089e0f2a93dc1ff24bd490e3049242a4f33c9402f816b1ce549de02691d4909b01244265275882a4842939c4930af949b6155926ca4e317cc31f526f8bde0eea8bdc611005603c48bd526d8bda07328efc5ef23bd49ae3079269805603f4843526785260c0292cd25920a949960bc9082a4c7082c92fd25f1fdd498682a805f1ce6123407a8ecea4bf017c0bb8e72a4bb1e440808080a2f7094c040917b03c9496e02f80fb1ce549662468ece903b20741e85255877643e4319525380ce040c044525180720aa40e6523d80c20b6c0f347f9817211f23bfc7f90efe0732904c46f20e544f689e83d2a40b00f404451e1891a41ca8dfc6192411447e0218088884f47841e9405f80be109a3eac04307891e9e1cf90a0840b07347c3410f90723e1a02fc2091fde0814767805d00be3c941068201211e3e1c30680370f4a42dc18981e680bf0814767803f0faa420c02f9055075a01ac210920f022a043c10681f5041208048398ebf211e3eac7f78f8700ba179401987a707f240ac8ea909d1dda0f1415585c7223e07349028f5e8f4f017c82a806b0faa420c21082091fde07d47d5820d211e483c08a9073050a09cc1028ecf237e42648e4851f24a1017e2138617040a3b3c91e811520e6043c75f805f041a0824100908f1fde3e1c1f685e500661e9a91ec1f51f5648f4907820900d23fbc928c1611ebd48f63ea9083085640ac219908f040a3b3c02f860b07c20f443fe88030f6e44842f1820904023fbc8628f87061a00ec0e6518583ee423a7b5d12103991f5610682090faa423a3f8c14303390816106908f1ed640ac10283f907ce1fc2102cf6b205608047c3820d211e08247f781f51f5608148c2803f20e63c9401b87a52476494a902d0b924093dae1048fef041a423c92c8f6a8fe3494c83942058212019c044820d03ea423c7d582051d7e3dac218842120e648f482a42058212081483987f103ea08241008fab1f0e183492a902b07f2494292acfef24aa100c8419259a3ae1c9c84e52558bca18347f780670c6621444279121247600dc82a8f25082e483a91bc5990325081624790990c1200f491b8201040a3e1c92a902b24af11bc1e25255a4a20f9c929c48d20a9494601d85e50c662144882912107764554227822523a148de2188f6a884f07d47d5420583ea3eac91b83e1084e08148155237822a00f48f6c06701111fc6081803d00ce02243f8902b08563dae7b590828fe31a5484c81f51f56125c82a83ed040b040c047803d0bc647b4839841d08624154841923b0e561e943f88fef040a3e1c01d91550776089491b51ed8bc61a5484c820904023fbc7c38497007641548f6923b061a1e940e65185808200fc01e8f871e4a3afc8c287f90efe00dc1048fee9ed708243eac72b1fdd120e1f08413083240ac8398695239d0bce17980ed1ed50a963c6878b224242dc0e6915503ca079c1ac82a5042a0de43be87d505d111f623e8573090548ae08d922aa49f051c0134f739ee64612926c2930599492e2e48666a493192c048c0910445453e22a914e8feb1fd425d524787120d3223ac47507950bbe1778154a48b0184902524387a21a5440e523da402461291dd15b1f0548de22780c6a46b177c34b8632a463165423c5185806a4612917c6c31efd479e0f391e707a5489e02185f5078d48962df8eeca43f0da40c9521985b647b2905c295024d4826352863ea407186c91151eba3d60f4a3fac7df0fe947de2fd8f84a36f010c03591b6a3eb01ac86751ef8bea48428f4c3870345477e22b83ba9ef301a487b4f73a1f2473a7b7cf731ef20fe47b751d98c1a07928e9c7df097d473e2f18632a393188c1ef51bf8d2a094c5e951b787be16fc90840d781ae07928d6d1e72189461622b914e9ee70fb41f18f72a2ff17ec1e35177823643da8a2c5770935450e0548026a283165c0c8513d90061edc0f251359e5a16d288cc38f034143de0aa90e5870e0682868c62b07bd433e30e83dea15b469c2da4e0b823646b2233c61508cd1b1686b86c488d70eac235488f8c524612441c06d239d21f639b90ac90eb1884901486d8c1e47ba435c361237d08d6323823490d306fc88c485986c24342426c3ab1c15212e1d591d8908b01948e9484380ca486241dc71922fd20e60db9134906f1cdc8a048358b42450a3adc5f50eb520ce2cc90e48e931cdc3a441c9836e07220e6c1b70399062e0c0818a877f0e8c1df43d3874a0f4a0f2c1b903c9078e0dc81e28ea31ce43a847578e721d5a3a9c7390ea51d3e39c874e90471cdc86747ef8e6e43da3a2c7370e890f561d283d48e8f1cdc3a347558e721d523d1c7ef0f451e7e3f7879e8f3721143cd4819908a210a408c84510451f8e42288108f271f8c3c9400990760022400c83b10010236434808c901f21a4407480790d2201a3e7c8750f9d1e5644187948efb) (ReplayFast.packedGroup 6 0x178c01687a7064900b692f80a700be39cc7678055000640ac01882af01021e34890802d053e0b0c10240f1a4be0bcc7d5860d0416423a053c0d100be39cc001902b07d241541fd8482800700b41798fab00be39cc76780551b82370c0538ebf01e2420c8f9908f00063e1c0178171239a02041f0840724121dea0b8c5e5005e183402a878d0f16448485b8839039a47640f3828d06b20934128810f8fb61ee4117400385e63eac016804d01e2420c8f9908f0c1a029c75f805f1ce63b3c02a86031b8a45ec908846f20aa0f848398f8301ee1ffc84391cb0006034a078c05f02f239ca053c171211e00b4026810f23aa42742f0805f1ce63b3c078808b005601540689211078a180c2278f87014e1e347b98080814f017c739802b0f2e448405381cd030e0a7c09d410f85e63eac02f8e731d9e0f84893878b22b6043c84184132481043e1798fab00be39cc0b8908f0c1a3b3c1f080f100561cac7f7810f08221b02087c2f31f56017c7398ecf00aa05c4847860d224e1e2c85b81e504961e4442a878d224200ac04e86450c661a3c850839f022e043a0b8cecf00be39cc078802b005a0bcc7d591f3210605c482a861707e6421a3d6c5f508d505c601685f5009a49d2016c05f1ce63c9401681711fdd1b06843905489eb0e641a6402d80be39cc792802d02e6420a16fd11d0399043e14481ff044a043a157d1cd1d9d00b602f8e731d9e03d401642a5a4020eea016c5330416423c1798fab0c1a017c7398307005a06e4767805501a219cc6e187ad01021e343c59105224242dc8ec81e7049a0944891905524b241cc15282df09ea40ac20982af0c8b179492d42af860e0abc32282b124b5191602f8e73005a07348f08f86855f14cc02f8e73005a37046e1909d0e5e17fc43792110fb6013c7c382af039913d61d185e3242e0eec27c84f508a21cbc43786450d82211a152cecf0416423c02f8e73005a01541798fab0f5a0204183860d224641540688dc11b863d7c03a851f2392104c81585e3054a496e0ff8f86a4b3122c06852419f0641528e6c05f01ea39ca3d6c05f1ce60fd43d69054a30b01241e2517b88264842891c02d210d426620983c48f5b034402f87ad1ce53716301804f0795215e30583f5005e179442b42f3a30a0344767805f1ce60bcc6e28f73880e0fd4839848b20a9371602f8e7300aa07bc7c3802f23990bce17981ef1f0d1eb62038483891641ca179c05f1ce61794017878d2242073414f81f31fde49b4372909c81ab047c27940d181aa0bcc7d580d11d9e1eb40f98fee81a33714931908f213203442418f870bca182406a86330d2a41cc92d927e9b8b4264931908f01a2120c7c380d50bca1824319869520e6017c739805500b6496206acdc51ebe034406a8ebf2132498c847860900be39cc42a8791224e3b3c0368f7300be39cc06a8ebf01a221543c8927c85e7017c739909900b2034406a8ebf22f63b3c931908f09063e1c2f2925720e6043401586090c661a3c850927f0f1a1e2c89090b71072073411282f28f5b498c84784831f0e17946e28f5f01a2035475f909900be39cc02a912724ae1e2c839915b22464154395862b0f5a420a893c02b00aa4902241d2612132498c84784830d2a41cc93280d101aa3afc02f8e7300b245ec92d8ece890749e484192650f22215406880d51d7e4264931908f0c12017c73991cf0c66449c81585dd20e6013c934848320a949e69319279211d49966e28f5f01a2035475f909924c6423c304805f1ce649fc0298f7380b2016c7d59055250241cc34a8f732056499428f841321a14a06315805f1ce61eb4932527f81a2017c73980d51d7e49f601580fb0101120e2419210a4f31cac0ff8feea24f034484c9263211e182431991cf0bba40ac2129126a4c307bc7d5525b8f16456c068909924c6423c304848d07a2415292bc02b0c1203f434a885790ae0202068c0d11b8a3d7a8f0c603224f013c90840d181aa3afc931908f00be39cc203907307ea4154204908324b642643d6862b091a3eac767805904a6022c06884749b8b017c0af8e72900712143c9c5170af90356931908f00be39cc06a83e1080e1004839902b0977012492b42f3a132498c847860923b2079c125830d05120e7c7f740d5a4c6423c25d8f870bca035484c860905e637143c6878b0f22448485b88551072073431982250d1e1a5418c907321423fbc089880285e71e4c82a805f1ce6015c02c80551ebe3eac767817705e63fba6e2c0d500be39cc040805f1ce6371408090729b8b1e4c93044bba4f2011c0de80d50f2641541d6909924c6423c304805f1ce6449c767808f00e2009c08d8f5f00ae4784040879110aa12ec08390730d2a473c319902b0bc249f484e44bb80be39cc023879320aa0eb40de91271d9e01c4047802702363d7c02b80d523c202043c787df023e1e4c82a9263211e42646e2848d24e641cc0c686950976113c8b751e1a5024782893c05f1ce6015406a9127239b03d4040512780be39cc02a9263211e42643c590b703de3eac23ac25323b103563c9905524c6423c84c805f1ce637140008029000600bc018802d1f0e40ac792860324fe41cc94084751d9e07bc7d5825301aa47348ec44758c06023c0389127023e11d4939528180be0404739527f8822213293ec60305960f2c05c81dc8f27))) (q (q (ReplayFast.packedGroup 6 0x1140635359832a064c02291a0a6af0a5c1a653558b8616fc3895329a6520b529a9c85b0f514c261d793088d7b1a0435e5351803a05529a7d0b903994d3604a8222a6970e3c3b053498cae1d1a9a3c7050bb54d1617b819ea68713047c25341819e068299fc38706994b1632a92c4a6530d1c124530f86da064a35ec4cb0d794bd61be908681e312d407840a78aee029a974c3e31d8d495e203925685db0f9c176487b87da21ea94bc6b126291586306930e88a3158422852658b024a5a7f7c59f1fdd490e1f69242879300341e451f78bfe4bd28efc37d24c9434e22291f6a1631674869447586ba4ba2177c36b21610a4602c8474830b00cc8ef418382420bba08cc183023102360c2808c837706ec1484dc186f63702990c595265149be01d926ea5270d84949433786de0cda865c35721953f767ee87190e421c7c7ed52278bfe4c82868c42d244d01de03b90d0a17b013c85e4dc18b42370299ec3890eb94bd61e1859925e94cee1c580ed034547de8fb847aa6731d947c051e982a247a299bc595098616ca99ad0a90eaa1d442b482e10fb54cce3b485b8a66303840d050d38a6a434a997c38f0eb94cb634080cca6570d5c7925329888a130c23f519b80de466a993c04d24b54c962cc8194a64713147c251eb871e068a176c60b0062178c2a5854123d6485a175c2ed065e0baa0f6c1ed033d4c8602683caa63f01a489451fb8bf247ea98ec5b10ed521ee0329242877744141dd41e590f6079298dc4c10dd521b6032886ca63300ec2f79154a4a317bc9285317825e04b450f43bb8bc60eea98ac39f0ed94c4e2fd83c2a62328dc0528a66a61f177c319530d8b260d8c3a3530b8f7a1faa935c3ef24d54c261d68498a5d304bc9745307952e28940528a3c8597012c1655305814a28d242bc05b10ad4c0e02d83d288db17ec212846d078d4c0686287b510020f523fac7f507754bfe22d84010775217e400885e8eef0eb4250466387c21dda330c6610cc6176a324c73f0c9215f241bc149029e009a165c2cb106d4bf61d583af08f14bee1c38151033d4be62ce859f19054bde2e585bf0dcd066e1c3814d03354bd62ff927724224bce05e8196a5e3131490a52ef91fa06b445b52eda01a39441f49036a5d70f8c1fd8e1ea5d3162c36f874922ce4352973c79309354b9628c857ca5c71f9c1ca52e186a64a52888c4c7229941562fc91110cd120de30081dc88a315ac22884fc8d07160c82a8836871b1d8c341838ca5bf1d4c70b90a1862e428296ec6f725110e361c6875ea5b720a48558ecea5b31be461452d7813a04a48a052d5816e064293fc76924fd4b4e04e818e99371b6464d52d1842a21aa093c4ef024d4b3e1ee86eaa59b130c2da52cb842a1964052822ea50b4a1444252c985421f6a963c44d013547962e591e4a58b163c3a352c38b2e0b5a960c215021d4afe32c8c94a57b047c95dc6c909e54ae61b283a0a56f1bdc95ad1631eed4ace3978e170ea54ac63b385b8a54b027495252af8fb61ee411652ad8b2e423a876d29321da062a955c4d90b2a4882954c4610ace16a2953c369254b04a40c752a38cee1d42950c36907414a7e3df878503154a762c085430b514a6e05b90fea5330acc0b7872e9023152c39747d186fe0c841d0456d85661f2c3e887db102215b427f52978a8613fa94ac215045d4a4e32d858f0e914a462c78836a51f111423c528d872a4a2e19782b2a51313ac29c850ea50f1b947fc5285903e13fa941c6e5211145ee2d0917aa5030ddc3a9527f899e16ea93ec6d923e53e1e360850e90cf219c34c85671f0e219293dc67710f949e60e88295059949d62cf87a6911b13ac29c86f709fe22343a9526986d649a28cbc4db232d49a614981d10599499633b8754a4c70a4c16852618f92207c22884faa4bf1b947ed525b8bf6484292cd0dd0e8907ae0f582fca4830a3436f911c8f17162c397878b0e89482632a91f5872a43243a346458c8a11728e6c763239947ce146911d86ba44728f3c5970325476626785b4a24f0dbc89351cd89ca16ea8bdc6f70ea5449e2cb8336a24721fc3f7511d85661f3c879c8850e8942c60e882cea1431b74397509d89a216ea847c4d10b71326e36e8c9aa10f19dc43342c38b860b0a841c4af10f941ce36b86d918093e0e2cb8f82a0ab2224815c8190b513fbe3d386d7112242ac8af4fab8b161fba433c8670ea93e1e40584609f071da48e14f73a37a08b23c6c38b0f193d7e87982b29e63224485587ee9e4b162c36b87449d9f1b5c7bb4ebf8cb62d4a739c72f1c2f1e044494dfb903e13ea6e1c597243d370637f87528fff051417447a786f61be43a94797851a1f6a3c6c0df03411e2e3c088848d8320bc44b46458fc62222241c8850f021cca208c6d721010cde05a819485e701348bf42c38ba2199a157ce9f1d761ca475e42a58b2e43f2128c59703290936126825100ca018c6fd4251849a385c0308dfe849b015c02c805b1e61081621191f481a3011409e40a78ae21b1202fc06d2161000e931800324f63e1a001c05f1ce6423c102905507ea182c017800301a2123c05342058006125c068417184b61f1c19b40a7814e41ca078c4af0549029e0809086805b141416c91e68007497c053805f1ce63b3c02a8003205600c415780810f1642dc1798fab01e2079c16c9263211e) (ReplayFast.packedGroup 6 0x9761c087cb04ba1f845b08c210db60d841b493cf04e20c845d5934117e11f8619192b88db7069457e425d8f961ce412e8369279e09c4104830706424f7c6218b9b17d2314436d8359042a19dc146889511321f843e38d0101ea096a621cc4317720a3488e8bde98870d741c093ab18861b6495153418cee1ce432b8215266a1ee4431929501fe1a62621cb6d1886085436c9299a1fe0274a05425d8f9651749a0929904ba0c1ca2c910f22ad09763e5945f28ba195c1389157061609729a0d45d0f96517c32b8381064209c48ab837d042a09749bd87c52681097612e90f51fe1517e0d28adca8bb06945a7545986ba4a640d28add28b250d294cc1a516191f2e13c8b9919a2516c1b48361279e09c4183832106462f9c6278c1f051a1b64a2886f90f9621bc94c545b834a2d329a3c36f268d5166a28887e9a730e040cf475786f61d5a3a4c4590e91089e1ac822705560a8469c54358cae50d2159c3510565515e32b90caa8ab2eac1848bb8a7130d5c84142e7a1521ce49c482e6a8a70d5c3a3545186ba50ce85494330ad21e9aa27d41d2409513625483b51f6511ce3138472a89704bc86a5449842a0d643be54358db21d0a951c6f925450a9e3dd877d054e08b29bdc65706c242ac9bd94118ac61d1a87ad0f50c8e50d29bdc21506c21cdc3dd877d05424dea9b0d36119722e6c32c8cd0a6c3504432a9360a82350445cc5447a1c61664419844521b24e12a22c48f2231510e340934aa883123c9a5543f86160ba23cbc3790f2d331636e8cc4982f1b5c60b542da87e50b45fe543f862e0c34618429985320bfa20ec41d01111b3627886cca87b007400780c4a8770074062511d8dbe162c097911c8eaf16843ab5433851a50caa1cd2fb18f90a2e1ae92c483bf0cd414581dea86f00f406254358b7e1a328c5c145231550ce39c86f905cd1b6e66a8be918a24f5466846d18da21b6c2de54318c3a176aa17c31b17f950b61888bf0a8570dd41be8c88a5ef1b0c97b870ea547057495153418cee4d0412d53dfa7be2ee41bd8bea81cf1574073464b84ce0a22134c2690c9521ce442831910e5077e17f81df04ad462e1bd86ff2316370269cc7e111161d0a12fc25f1a71097633b8ff484b309741988258a853439c8bd415d851a224444987cd0fae1e0415982e902ba1cbaa13c5f30dc550962c9911ca69f17bc9a753a1a83a4e8406354238df239caa10c353045d507e005813880970b4402582cea83b005400580c6a837008400980c2a82b0c4ca0a54198dc24fbaa0bc54f0a96325aa0ac31b1861504e8a393c4a823196c65b450f8abe143a9dcc20305a54cee076933b088a1a2c8fe849d277213043cc540f8ba21724389540d8bf219a2a05c3610cae21648ded1bd0e8517f62fe86688eaf1bfc3ab5409829a493a9abc73d26ad501e022804705a533062a58cc0a5e716641b692f2a80b1114340849ca8071b0c87786e0a803150463e47ff8df61ffa9ffc6c10a154ff6277857ca7f70db49c0c13527014e1686b9384a6bb028c32c858910cd0f261b6859910660f249ae53f98b821b829aed35d261d36ee33b8dba939f273c4e98026a7ef168437f8dc10a7613ac0a28f86a7eb435c2cc89d2a7e71be43c553f1859a180416853ef86da04d41698047031d4cfe03a815483d70e1c0f5421385264cfa0e2c2cf069a0714109822ca7db163c32a8748a7d70d8479253e989f615ac22e4447888e0d3299ac37d0f864cd2173c37921521f4c17387daa7bb0e0c9ee430185260c02937c45524dd4f9e1be867704b54f96318869ca7c34f8466653e38c4e1c3a9f0d1e918a14f7e1bc837d18a54f763b2875ea7b715943f984fea76f18649db4867895e0df433b8866a7b308f416653d78df21cba9eac37925454f4e09690d4a7a3004c0128138a79f0e041d046258c4a1a329e6c0ad01354f2e8a8819ca7930f6424f53c787ce38fa9e2c29305f94f0e0ae8df8a46748cc0cf53c186d604d405d818ea77f21fc8548dc0a77b459c3a053bb8ae612829d8c36b27614ee622284a0a76f186c3b053b587ae12629d9c67321521d429d8c1db0be60b3a9d7c61b0e1d4eb61be917aa75719dc9c7c655095e21f434c832b10c606843e1938e85770aec1a653a9852a0d329d3c36b03b204d416653a580d205529d1c62123ca1c3a175c7d705d54e860078154a73f00fc16941eb829a07aa9cec5a123bd0c060a88300a737050c0cf539981824e5e2cc8f84a72b1be43a8539382aa4e4614a811b05994e3e067825aa71b0d5c3a2538b8d021d829c4c5690ea54e1e1a08295270b45440d052a38df24a8a173c2e70ea11126224852aa7070f5c21b464b8c964d329c0c1d305991d7e340875e84ab033c12a537f8d0a03b4978537d83864d7a10ec73f04394cd699a8256a6f7195c10a822ca68f03049a353798b8a1b82173c335049e0b9a073d0ab0e8d039607380e4a6ef14842aa478b8dae152c3c552f3826a4bca9bac6e1059d4dce3588248a6e31b84168536f826604d4013536d8c021b829b5c837033d4da603781a0a6cf0e243b0421d843a0d329b2c347067a0b3a3bbc3af0eed4d8e0cf90d902a924f649e89410bb527f64fe8a010bb54d8632b8b8ca6bf0a5401348118dae20429a3c599032d1c263849346a6bb04cc01344498aee1262223c4470892088a9adc193032a)) (q (ReplayFast.packedGroup 6 0x59439e873b0e1e34ba16dc20105b633940b28d2285b7080416d862119fe349e0b28d2e85b70804126820306920d1417e862d1a4e0b6c6968d2aa9b3456c91f4d2d8b7e1cf439386e11a59349e30382030402079c3da880129b21414a768d2702ca33baa76c20107a60f84a7683f529df4784a6254ed87c2080467b83e723c233aaa75cbb70dee2ef2a74cd8107d2340a422cd471a4a356c4228d68a9cf539c67583f31ae1539e1f283ff19dd4ebe39e873b275d5326a648d6929cb1c9c6e954c98e425322a71c7211ab953863908d58a9bf35b43908dd6a98f532ca6354dd891635caa6dd4db07da0fe46b854db9b060f9c6b954c7a98e357aa6cc73b0e21535e69581611ac153561a2819ea9a71c846c854d18e421c7c6af48838842147c44154cf8e7e1cf40de83ab0c06176aa66c6010e3a36d2a65c72b0e3e35a2a64c7191acd531e3908daaa98b36246bc83e919ed35f62f185e11af9530e2d58792a9835304563865b1551530632c8657155519763498641045219720f2c60d03c952fe86d9127219952f62ca91c2a9770cac12d41cf8bde073aa5cd4b929763932154c2a905563ca2a5dd00907fe412aa5cd4b91cca0fa480f54b987ca0fcc71e54b7816e11f2a5ac02f0101460e30b9182a9670ac47714caf9726196c65754b1a0be41c427b900e9927324c54e84a51551324e25984ad19254e369c6909e839f073c1df54af896212dc54b541f802e507a9c6d08509ee40b29b5c38126d54a7626485b490f3458c9c644538a861b5c2c7873709d6167494e883d107e1fcc85584fb0e8a1d0419684530f9120be4178878a95b4bec51052859f561b7c94242ed80b60bb2366c369279d0a6e14d86cca95700bc0fe488d8b422232915c06d2455493e036924e88cf019423352df86ee4b7aa54c36d26de4df416a54a78a3e5272a52ce3307f23972a51c2cf24ee0b326f1c3610e89244648886d7124d03e608080f91bc53b3672c80f51d9952869488a3aa93f489c9b2549d80ea0f7aa4dc62b0bb54ca699483c4a93351fca40ce3329023972a4bc5bf07bd52561a08339059d524e00e800f018d52460d881b31175501ea03916ea91f0eb4a46c57b0931522e0d4889ea913100480554878762175c2e6870f0a5152169b78192a8ff51fc80b83e92085520ea3f8e3329030f9c720547f87ea10047ff547da74e168c141876ea8f73da41e1877b0bfe0b4a8eec5f923ba19baa3cc5f30bee0b3aa3bc59f0d0551d6a3683c4a8e7151429e8c72a8e337141675329809e4ca2585c6f9161551be1b1878aa8db0db409a8049031d51ae1b6937d05a20b3c0de936ea333166423c41ed8c5246640f640b38166009aa34c4ad18b1519e9a5838f0f32067a9d3c285274d519681a905d07ea393aa31d227059d217e14a82d486ab0d541a9835715c119ee42f867aa48f1cec1499246a8c34d5488353a7a74e1d94a2e545f8bc621eaa2ec5a3036605040d48a22a8b717fc370532986d6012402693288b970f7c2e584f280df01b403793c4a8b316142c18c6ea6bf0db4871935f069951462e585bf0dc14dd60de81c326e94e6633284c527314c9605b9324a6eb17642e39374a8930db42e8934d26ad50be2bb84a0a8570b443619370a84b0d4c1ab8a48a8330d5c3c55371a7e24dc2a05c31314e94d4600a9350a74f06cc3b293a7071e067c340934b0dda4ae4a0581b114e9502e189814328160ca4a0c832705d150663e9886f03622a4c4088a8aa81706c4549878b15154eae2eb85cd0e254e9e1c7819f2232038c919910f0d024d2c1b6873b21c64ae4149870505ee051c1a681b32756088c9d3915127bf06c445d53ab8ba61704a0c924ea713129c9f247ed86ee1fb48bd46e78bae17143735379870e4cc295cc0e12231143e28787eea547477c87392c49d4b1b64a124cc587024cc260bc28d289122061c187e08db7180437142f985f2331461042f98db2305a177c32106460a720b8c28d042a05c212ed2a304ba4cbc0668673071e1b6c39d888106de438c88c819f214a4eac177941505f24f0495c9151140e28049c4899e85f31b2c19282331d4a123c07f8fd485df0e3c0cf873b275644641b790e3019a4cbc38282f705f20d341198095031e123c9ef93a705de4de4a0453dfa68204f401f8dd8a7570dbc090811b0466063a440d2a304ba03bc440537b85ee0c92365c2f90d954d0618c942ea547097436d8369279e0c8c94cd32f06d24f3c1c7819f05ee4464066873b0d960d348abc27904d11b6e36d81409bb3455c07f81011bb1455e74c80fb1c41308e48b81ab13351b6e13c86da9103443414446cb82421b2a435cb4f0356321a365c6cb05391b6e0a0945d28be516c12e83830fc21b6c435910d22ad21ae0668673042a195c1b0888084bb097443581af191121ae13c910f25460e0412e8cd3173a33545f582150fc2308c43586d9253232ea951c25d034a2d428dad10f0511448ea2891229c2f1fb46e0425d84ba385c0d78c869c2f46d49a0825d02824a8c85292b9221e19542c784af26f64f7c33b8e16a68346d412e81412546429495c8387221e4d049bdc1af178d4d06a1593aaa57306bc63552a3a21e09740778288a36b09740d78c84a19343248b24e1790ce420c34c80f3065642ca12ec27904b934069ea8c439c2e1cc25f8c7c7112a4f523e5c2152369) (q (ReplayFast.packedGroup 6 0x39041f18e4e9b570eb41d58dab07de0fec7ff4dab875a0eac80583e920693656a1187a69b2317142eb86e09b1f165497e4d8d875e0ec42d7857c9b0742e49364d279a4e0eb41d58d829b1710049e34d839b0638bc1f58e309b070fdc1f28e3e9a4f0ffc6934d7d8b2619149864d73899a35a26b8c5ad21ad35a61d683af01c2126a697c681093134b639d90d69a4f0eb41d5840507e63ff2689c4f9077d02062df85c90cd5015602a80f7080e0202687c5e50c6534261b086570b0a1d1a61dc3e3240249ba425c03b242d189e313884a8a0f15e42948ce519fe33bc67a82dd0a0e30ea683c72b1ac5013e67e87190e4a33fc0278cf490db1cec35d9314909b366c38c87251b3a013c6ca47b5a29e43e43058697239d044608881948c531aec3da42f58e7a1cec31482f50e1d1bf637e88488c4b1cfc39d82650c4921163da8dca903b36e438c8dd48f6b1cec98e47178e36000a36dc8e30caa231a303c5b10e761ad43b546039a5e33bc1f38cea8c030504a2e8a8f034e28b22fed16d19e20fd46c144778af61282165cd891af20f8c6cb42918e7a1cec3138d2c805707bc015423d8522359c3928d5e83ff1cfc39e83ad293500ae0ff802a809f1cf439d804e83ab1cf439d93e2809f189c28e870c808f10046b9402b8406013c0ea82cb0e7e1cf439d81bd0056011c1d685db0c0236d411e85270e1908f638e8db6808f080c027802b299e35340ea82011b1253140168db7299a17f2015c477009e080c6a6805903aa0b2c39d86070b9a16fc2fe86270c42180c38882d903ce1ed43c880471a1200ac07d820101020f84a7740479b6636241008047047a077436d8d1510da0f841f794c5109a365a36dc23d008e0cfc2ba81bd00da023c08294852361180e290817d1b4117f6027820303aa36dc39e94f48bc346b48c14477809e08041018cf688db1484386402d8c2e019439e873b0e1a00b438742db8e7e1cf41d69430809f07541658201009e11b467282db19d511ce023823d05db04148d042db840211cc677872b19ea147c176873d0e760b6a239c60d04020f9c3908cff08e61cac8e7872719ea349c67e8d030a4248bc67d447387ce0194763446d809e0754165873d0e561c84393936d0e7a1cec6be8da91ba637546a985211efe01643868dcd0c4e363c9218d9b0d764c72027c1d5009e1784148c72b0e4e36a2027c60303aa1cf402787270dc2354a027c46d0522533c30181d50e7a11cc31086e10c06013c1e591e1084a11dc3938d9a88ef0fd491d884f0e4e373434a926b0ac2343c23b8dbe88e70a4423681d508e653942f0c6030e7a1b82239c3f5243911b630181d50e7a1b84100872719f90a4630183ab0402075439f857b0aea06f41488cef08e60bb63908cfe85230a441768d8b0bfa1ac46c942ed8522075430183ab0e7e15ec2ba81bd08e60bb42fe86b129bd0bb639080028523075414882ed0c0606f41d585750e7e15ec2398721299636aa148c1d50522533c30382cb1a9201643908d9108da213c85b81e705b217840be8d868bc31cec290871088db53c42b04291a99e1a3c2fe82911b161a446c6862129a50a46a67860307561cfc2bd8575037a11cc31187211b9e1a4400141d58402339c0ea8d590522356c17681791abd0bb620991e085230a441018d60852307546ac94cf0402339c6a3805907ea0a4476382ec87a700ac07e808085db15846b185fd0d6235b2148c68f0bfa358c34886971aca35b46ae86211ad21cec98e94d083ab351c0ea8d5b040635842f1820119ce0fa430b8059103a080467382ed1abe1cec34785fd1ac61a5c6b6931d1ab9075639f873d037a0eb40ea8d610bee50c20eacd470596080467383d31ad218541d6840103aa188c6b28291239e1a3c34885fd1ac50a46200803100b2213c42a90b70f220a440408d13020212346ae41d58e7e1cf40de85db03aa341a1e9c73d0e76149c16dc6270e190b2e100873d068a1cec1a482fd04060b6c6738d471ac2349430688451ad235c41658d5908da0f4c6ad862702ce1c5c28e8d5e88db1cf439d91cf0d1e17f487592ff1ac50f4e3068059109e42dc8ad90c5028a0f4a165c20119ce080c6b08d7100b21cfc2bd8575037a0eac30184731ab63b1ca6786211aca06f41d585750e7e15ec30184731ab6013c1008ce7040635846b8873d08da359c16581d10db511b630685e10e4a21ec3198d5f1aba1a442368d62859742f419f8349059650aa6b8c40107ea35646ad8627299d211610082db19ce34941018d61108a1c646b382cb02b23462422c20305b635846a38d25067642dc427860d0402339c11f88451ac6101c91a4d078e7a1c6436d8d66908b080c16d8d611a8e349419d87b1220a0804673823f047a358c6838d711ab253c42ef8d471a4a0cec85b884f0dda1834422863329ba4bfe3488d649ae300ac2ef92fe85b7080c16d94ed29e635c2a7ac71d0dc236d2a79c72105b517f639f85fca9bb188ca6794dca9db080c100872119ed349e39f868f0d2233e42fec23f0bf90b6e1018349068a0bf4100873d0e760b6c69393e319fd349ea7686271a4d53c61f091e0a9db0eb439f873d0e7606f42ed86011ae2539438b851d0e7a1cec2bc870f0a5935c60b28d2a9a5b147438b42db86920d1417e820105b634b2697c3f5080235c2696c73d0e7634b43878cfe9a5b) (ReplayFast.packedGroup 6 0x274e2e985cd13a527661d783ab0b32030423d46e78b9a174c37389d3a21e1a324dbc5d30b8a0eaca0d866908f91dfe3bf88dd095a2762208c8cd026e065c2a188dd0ba617143338d9111c61b6c208499f8362522a373d1190dce123c1d683ab086e083421a46e7826e065c88c89d3133e123c35a89b31382174c2e283ab1b22271433386e7136d274e35a8137032e1cec48d8905035a4ae446049cf8c2e019489e40df81be44623bfc4ab0efd26f61ab92c4933f128c6b4899f11ba12cc4e0499f896e12c4460497d992612aca57496987ea38c2353c3af07561a9c34f919889ef0f8427b484b8366212a4b1c1ad11c524f69d3875e909724f4269884a927b1a0499c93de9237166486b48d7863a0e82425c3ad075e34ba0cbca0713ce1b5c2a5858b12c6267c4de884b0eca282c0cb88d710fe2214854881f21aa13fc4f9856525f61e9c4be48d792c6267c50389e70dae162c42585d30b9a17142eb8de304fe24f2425c5c50bae235c370884a91af26f4696876a9097258c4cf884b12360da446b932513fa174c2e2866700260094010801b139e281c0cb83ab12d2279c2a586d721023c8c814855b031a3af422b9071086239c40bb83231fd9235e4b1899f137a1dac1c1873b1402281c425891b0ba617142eb88d71a5a44642cc93f5033e199c4fe89e70dc212bc2a586d7210241c42aa8521288126f64b1899f0506258c4cf825d137925a650389691096246c0cb85d30b8a009400985990cce27f44f3813d0dbe3c8a4b1ca0706ae274c696857f12c61d14442881f032e279c86a89f325f60c6c4be83731351274e5058377140e0d5c4f3932b11161e1c18d839492c7258c50349bd8502235a425c84b1b65065e0cb8db31236235c0948dbb0b3226f40d7899e937b004c0108369031e09e40634197832e021c4de84f78ab61ad20cbc19709ed212e0d38281133d065e09485d30b8a175c1d58d8d11ae05ac4f3812f12d20db40cb89d3031e02d4425866f1c6e13e43708e70832f166405b81969b1b05ac6c685c50bae25a40b681af133e281c4f386e106461b5c7154dbb825206bc0c98369133d36ce0d288d689ef13dc48d4d8d825e279a168c36505a128662cc92d493f31b5c4d447738ee609724d4c35724b126161ae90dd1f55258e36b89e685a30a4c18e82d092830a4c18e837f05f9212e503865b12811dfe25b88c689ef04b44f34111a1ae1cec2e685d70efe04443868dd70dae286437b89f882231dfc27b81110aa20cfc0158349004a004c1d58d8109f2348409e82cf0e7617342eb86d7140e212c387831d036626a2425c73b14320cfc0158349059e375c37c831f1309044601280130756360427c8d210272044436b89c48eff0eac6c085eb00560cfc1a48025002636344b182d502721dfc1f081108eff0eac6c0802b1a8a00ec3bf884a9b4f24140d489bc82230eb46c983ab1b020cfc00d801307c653a46cf8111011136360158d45004a004c14f82b11a4f04f469044f78756360409b8daf09ee15344f343b1875e0ec46ea857c8dd344ec2d441378dd204dc2da84cf1a4d04de6c68d27026e0eb42dd86a5232536362e28d270d6a26dc4e286d70bae1b842ca89b30b2e24142ba80130042363427288c1018a02847614d27826e17342e286e90c7d341e3468dba92b72484257889e8dd313241d683ab086e083409b44718ece44fc154c48f0b7507762cb8d2c826f0aa4238813703b911c61d683ab099210d2154c2a9026e0eb41d5847109c210d2238c6b513162704a5f89c50f1a254495c89c90cee11c46b446e78caa52c2238c4a309b621f44d942a9826e0aa40ee84e51ad10aa61d683ab09be10d20eec6b5118206bc4c54137850604dc2e280250026175c37385bb12b646a41c086cd021a45bc2db83a108e20d9c1b281390dd2077450889df11c6249c4a580a10cb20aba0eec5c50026077449b83ab271a3e247f882a912c5256e99b86e78dce25162ca92cc8dcf04dc35a85d30b8a0eb42eb83ab0cce1b9c21a89c1138a26cc32a86e1136e1b5c7f6908d0e564202373cd8d026e13243734937926e276432d8944926f195432b89368dcf174c2e286670d6a27044e289b30caa369c6838db0826f04dc1cf85ba826f132419181370b2e0da46938192826f1ad4482802500260c8c4ad813702561b9c4db854b0dba3c5a238c5d30b8a11c433346b59d8e36cc1d686b521720f941fe83f7206d1ad610686b4a17b165c2db50b9875a0eac85c900108063ff285cc3f107d640326d9c6b5075642e4763820d1b6542e685c83ad07563ffc35a820d20860fe481a86bb209542e61d683ab1ffe0f842e685c51d8e40d41fc863f20853b1e35a83e10036004c08a80889b6736cc80583e720b936ce1f683e3202d349e012801302791ad61d583ad1b66373c1f085cd0b8a18fc1d583ad1b66349c6e786b52971373ea3f83f308120ffc8004db39a4e36cc85c86b51b9e3b1a85cc3ab075a52e26e7c3ad0756373c6d5c3e507e238d2693cd271b55073e01d81ce9d8f0eb41d5948093fb174c2e685c50bae27f44e98655140d36ce2e285cd07c236cc1d583ad290618fc72e4db38b8a17341f083ad1d8e0f946d94ec787560eb41f085cd0b8a38bc71983f10c7e38d26e7ce2f1b9b0ff47214db387fa18fc72148a591ba238c32b88a49b570eb41d58dab1c66))))) (q (q (q (ReplayFast.packedGroup 6 0x4c9c8a644cd87061d82240c363014a43b2208c66d0bf611ea1d7c73b0ed902ce7b781fc8157004c05580b2875b004c0589142875751cca0042998d860a62177c6f725bd077636b909e832f207c4064013802607740cb40c58dae162c4464013818a004ca4841378dda42c2088c655213d031624085c505de065c08885d70dc20312088c137002616b4696876c818b04dc06283ad022216ac8c942ef8b4613dc0098d730366262a157c5750b71006e36b888c8027331426683af07020eac00d81dd032e03140cf801311d24d2c17785210821004e1d584cd0036174c2e28667002622ac46e86db03ba03143a582ae802709b400944cd802607740cb90a5133d0ebe00d81dd032e03141d684a30ce21dfa1d5c1dd140d0abe3b58677213500861bf802082170c7489740258b3e477a00dc4810036077497d8025018a0eb41d784cb093100960cb85590d6a135a00dc1dd032e212c06283ad004a006c1d78381033e12640aa84cb0ab6521a083c6e924e9004e662801303ba282a010c31d24cd004e0108481002500860ee84f7032e004c08584cb09ad004e083891b099a077408584e700260084063868b0b8a175c37081970ba619a4012921b027a0eac366876b07320abc2a6820d08623f6483c872721010abe062802106d21d840098025018e486c09e81dd032e174c0cf910f0a9a088c92393ab0a42104415780fb1cbd0eae0ee80130042031c34581970ba6171433480c5073e0c741048f811cea3b0407d83aa899b042c94d84cd03ba03141d684e7021a044c27143ab914a0eaa271d3bb21f91206269810a875723a447188cd1fde22d2085c0c52611041e06283ad291a1cec0ee83ab020e1ad40cb810b0946130449989c5139227042cf865725ea443c4a8410b8e7607741d585d30b8a19a4345810a8757132c26281070d6a271449985d30b8a19bc4d9865b113d042e3b58dca820f15d42e686a7020e10bc30386b924e20442083c1070dce1a9c2ba83af0756043408586030902138ca0d46038ba61714359866889c70cfc2ba81dd032e0eb400d83ab0326483c30184d783622302085c10b0d4e041c2e985c509ae19a4422410b8d4e041c26086e70d4e04341d783ab020e15d4326848128360cfc00d810b241e064a085c3ab020e1a9c1d686031266271432b84c51381041e0ee86a70eee174c2e2866f0dce1ae4083889f021615d487e88ba82170eb41d5810b09c6180c4d989330cb6271245dc77709960d141d680130756067c8a986031b4d227e35d8dca820f004c0108107018d1dde2e985c50cde1a2c42246e7818a1dda353c0c5291d077606283ad075e04dc0ee85b1093107760628137075a0ebc0ee85ab0931114e1f684071c5d07762e285d70dc20442062c1dd032e114c2cb80c523861aac062459b8b1613ac097928487630e1c0cf411182220ec2229c0c50506166c48084531175166e22981af034e227a0eec4532922114c0ee80c5002600842cd827f018d166e35385d3018a166c1c080250026008490d90fd0aea04f4355827f0d9a088c15b46a788a6267a2cdc6850189114e2298d6888fb3f2c7d983e71f7d114e35680c485df233447188d108a6231a0eec1dd089e031434783ad075e0eac17786a708fa4664350859a8ccb38f44a58e4c85df06a4177459ba02a410483789e70bc6182c8e79255109e0004a6c42ef924e1614062884b125a167c0ee83ad075611f4177864d0cca1a8434f88ef13ce0d844828747086a2224299902a88fb131406242ef875611f417780b9133d0bbe6b4941a83bb0ebc1d584a303ba11e48cc8d69018a212c17788e9035a24b2177d48b0afe0bbc2cf84a3018a19cc1d681ad12221a148d388f5019e0df43aa8891112a42ac3e394bb0e890bbe4b1892683bb1a8c062c0c50946274c39d86e705de07742cd8d8f071e4cc46b893d1121627cc0d286db119a04b4793490b92b6242a2cdc5d30b8a199c2ca8d2c85df274c0cb80c50e76166c48d82ee8b3724dc4e989210eea031425189d90b3633144db459b8e76166a4ecc19705de065c25183ab0ff2267a49bc19712421dd406284a30ba61714334866713b233144cf49219a5e274a177d2b90efd03164e9838f1a5a277c49b82ef12421b9c00980211402077499885950b5603149e8868b1d663c340c489fc93bf0bbc4e986e71a5a16b43ba4937924224da4a5c3e71cdd24de2e985c50cd10bbe66286e713a60bbc490941b133e065c00980250272174c2e286690bae34b42ca85ab0d163acc3708f0d20e20624488459b8b36435a345c9371422252c32c89de85df274c39d891b13a60774373855b0502274c01085d312421cec1c1836905de0d34345822285df0f8449085d30b8a19ac64989d303ba065c1c186e70b9a0eb4012801b0bae09c4177819f0d9a36343ac91171b2224dc81c80031f4248747e64d918362238a490c279124136360a885549243274c49081dd0eea34be3738a01871e067c9bb932e924328044904c93a88a274a490c92113a61b9c505827913fa1cec2e985c51ae234b42ca85ab0cce22ec0d586db20e922ee0d288ba9417282c0d481969417227c503c1b1032d27f644f81af120124864fe8a011242065c0d688dc94034ae44e949fd93a61b9c4fe85ab1a5927f64908d6913e7069446e49e7875a0eac80a904107ce41ba301c6032989) (ReplayFast.packedGroup 6 0xb3c10c8d9d020245ca10cc02f0e3a351c6ae810102be34948e384671ab5085e0158d351a821c746a141f3800a05e40bb8d5e83cb17c433341e38056078c69a8d41055a345a0f1cd1d05560ac468c41e18be21abc3344057800a015c6b0817719ed07560c2917107a5015e002802d00ae07d40158d3b1ac21cec6a6810f001e00fc0218d1b1af249443d290b722b607549d281e11b6e1fec032805d0e46362468a88831b41078628287990a4236246d083e5230507566a6834506920b6417f90c50f323622087c06901120a14082c2810ed9015e00294d680ab11bc8d0404f80d6447a023c3230dc90016016886d005a00ac39d804f000a17942ef92971a790016087802d03e60bec023804f00aa001416c802b00ae0414428884f2242456c1cf81d503c2350a0eac02b0e7607543888505230634dc0f0c02f05bd0416306873b0209015e027802d03e60bec023810f00aa0014306873b00ae2144082c1e10c65015e0f18105009e00b40f982fb008e043c02a80050c1a06e402b884883c7011c02a873b0df2271a082c6f300a9015e01681f305f6011c027810f00aa001417082e3060e1cd439d86f919560e7c6328357072a1f943f390ab00ae2e24135827d17ae32a410c867519b61f6a02bc2170ca650443ed400585b200ac39d8d331a9635440db85e5005e1a540f28609073e343c002805b10a2214c6a491210fbe075441c8d55044a1bcc42486411a9e1ac43368771089e168c25c4055821e013c023802d03e60bec015873b00aa34fc6a8839f0c1a01640f390b70eda213c3478d0e80ab043c0278047005a00ac39d860900aa01640f381e3216e07f4427839f0d2a15843b686b11a7901560278609021e011c0f9802d00561cfc2bd85751a66352c01786951a1e214442a91210f2220e402a822503ca015c69181051a0a072c17a8d4e820b004c0f98d11005a0e7c6a5810f008e0cfc2ba8105011e040453b88bd150e50248618045032507960158d33005e182434a8d0f24ba21520f1c60903ce42dc427873b1a1e07863479314821f004c104804f008e00b40f982fb060e00ac39a8cf119ca33ec6718cd9073e06e430686950bca343c43d8851109e33bc8829121216e21740f28cdf00e2104404e808f020a0cec002800100c2073441c8ce106b208943cc8cff021e078c12781e104960a240a886b107be33e42e7926f249e012467541e18e6a1cec6208c290e9a19e41ca88490fca1afc3ed410f86b200140dc81e105c60a3408786fd0cf9043e3218641021d0cee0158ce30c1a343c42891210822041404788530fbe213c85b8cf103ce0b640ea8cff067633841cf85750e761db48cf85a30b6a12e428f844f04fa4e82208c02b19c61cfc2bd857519ba00cc0e5883919f2089417ac6b1082219a20f2c25300ba0792027c20b1b2e00b40f98d4d008e0e7c0158d3b075e467c34785a3041233dc0808059296a474c3c740478416011c027820905ea33dc0af88611a55013e6cb8da1080a082467b40478412013c2de8047080e0fe46754047808e33c2027c5fd009e101c42645bd8e7a516a17dc39f0d560eba165d4db05950bd62fe8d9719ee0fbc6c44115a94e067a01bc61700ca4c02016c2fb005a1734681402d806e16f417a8d57022a364c305802b1a8a0d1439d802f07ea00b42df86211ba2174c9818505268a1c422e9c02b1a8a1cfc3fe88012242215441c8d0f044a1a3c34886691b9516f608a8d930b9a340c1fa802b1a8a00bc6eb860b0bca18bc1d281b70e76174c6ab881d0d4e0b642eb90c50bc2372c3d887b70dee1bc489085bd1956194c41c46a7822a364c1fa802b1a8a00bc30585e50e761a9c35a86fb0d664c0c8ae91548d6b178437b8c408d670894317881d07ea00ac6a2802f0c1617941d281b70df61bcc98187fd100244844248855039a194c687829f1b961a3c82a46a78e7632ac37c8c3e8baf1cf48a545d383e600da2e6c209006d04561a28115033d17162ff81fe822b04544308dae822b04546eb871f05f736e41058036822b1e64a6a4037806e35b408a93af1bae1c741208dd4822b35b439d8db90e4e537ca018dd4806f045401b81f71b7100de6b680371a06171408a82fb29bd045616c8d6d0056351401b8d03005e0d1439d83491aae0bfc17e87991b2643143d8912124da05f46ea8daf022a14840e692030bca36e22e2c1651a6111b639e83450e760d2417f82fd0c3611b2120c73d0be61b8208ac02b1a8a0a7c15586e51ba900de6b6820d1b72174c120820d1b7207d46ab85cd0b8a04546b6802b1a8a0d141a4920f1a4200dc3d290b7248a34c48a9800f008636041f38d9323b6147c17f8154848308346dc81f51aae17346b6802b1a8a0cfc1a48017001601ac0348d931a620f9c4218d810f62090489082cf006e349a2e6c5d70b8a04542e6820d1b7117366b685cd0ba51a2e01f91528b9b00ac6a28d6d0e7a0cfc39d83490b9a348416680370f4a42dc92287271a623754a6f85210e2a180e2df870c8b9b35b401f920f22a601ac69892191b2517166b685c5041a36e4a6f8d9f0b9a175e0fa8d568b9b17342e9c72b1b5d17360158d450bca476c6c9887b1ba2188401645c59b3e08346dc83ed0806364c6d791db29bd13de64d90731811139e08f90d90672064a271c597231a478c0cf44d7a3d6149c24f447f88fe)) (q (ReplayFast.packedGroup 6 0x2c3a153c359054d089e114822682bb0c340ae48c1a4664d8a0efc32f03bd22f639c933491774d449d048b5a6264ca217ac36d05e922ae1ac94348fff0c4c3ff424f8386093a452c19f03c24462446c84b116d1e3e3c7888d116d227e425894c913707040e1873b07060d3200dc5970b6a064c2a889930252006c4cb488fa14a230a446c1b113350b9e37c82e6836b308c07781b525dd220e2a8929c909b0b1419246b3909a1aca43dc0a325c121b67fb857c90bb26844a6867713592156478891d0cee24a2429c37121c5213604f80a11269212e0d3880083d30c7c0f4484581c2134489a480192460d5c18d8801125221143f68912908b2004494892306360d5c486878b0df24bec47c480187220e3c36d880090731d8c996483781c243da400d33111351ff62c586d70a7221e23c8c5510b751e3e0d781b311a51dfe146911c8eef150437d872e8e9b39947ab81591e311cd639c82150cee4cd2373c73b071e438a35cc6b90dce257a395c709128e250c38ac65512691b0e0d686c28e131c24506865913b51c2632d865713a91c1e3b494bc8e0725ac36c8a0c8dfb237c36c88ac8de71bcc0d981a911f91bce48b81a71335176e2ca85da8de31bc40b7817902f637a2378c6f11c4605b46f846f182ee05ac772416382c61bc40af816b1da51bc60b18df102ae380a0b1c16f02f2058c6f346e782562432198c88711161ef43c3942106620e5236dc1af034a23f2361c9230cae23aa09fc0110046165c09f46798dfe19e235cc12d025e23da35ac6b50d723bec1fd8ef08d730fa41f78ef28d6b37b46f583e31bdd1ace47580a3120d1a9e008801f018648dc06346878b8e1764370467d8d0e19f44b746878db21a1a348c92f0db2251a343c6dd13d519f636b895e8cf30a34a1f41e983d244ba33ac0a301422b8a330cac50df229fa329c06d00ea469a323d4c1147e291c32a8a488c8736ac717462b8e6e162c3ca4607898e3e122e9c607189e174c0d98c328c5303840ce4627871e446411e844521b118261c5847a8c0f174c6198607035e2a02303c5d31866449c5b78c55188e0c6c1a9932b11161e343c39165177517f6094930e8bcb1db42dc45df8be6441a2edc4c30b71174e4bf85d70ba6313a2ebc3690b2e09442de81928ba706c46628a808b9b1b7427f45c58e0e1c0c08745bd9a72119c8d445618702511a283c48f0199136e3b383830eb911ee0d08013033d11de36c831710f1091e3448687021d07561fd81d4847308e4123834c88db0fb425c8815247d119e04780450025113e0d08339032910463238623021d03e607c8ecc87a71cec1c790d887930f0405e847a875f13ac2ce850c8677165426d85b880bf1c4c923870c8027004c02f42fb80264daa17ac01329090b8e009946a85bf004ca5442dd80264df2165c01326bd0ac6009936e855b004ca04429180264f2a132c0130791093e0099386847b004c8a840e58026039210dc0130e11085e009883683db004c33041e1802648aa0b8c013249d0456009821a821f004c2ed40278026009a084c24505d9015e3b5825c805b185c03280f125d2343a002c02d000a015c0f08115021218a4317802b0af60d141a4810f02e21e64a5382ff0c461274441821082e3043c1a2834905fa0a440b885bd03da36741fc8d7e83db07b41fc94e283db16f4a704171821e0d141a482fd05225322087c3490bfa18bc16591d700860d1439d810f05fa532439e873b244a1c3a084c11503c2015c3178005005a00ac2bd873d067e0d142ba873b069206840cf821103da042410b8195047a0904141827104f205c417f92fb1efe18a424c417180560d2419f82cd0e7e05c45968af7160a2cac56a81e30616195ca068d6282e30d140d080cf0e6a1cec0c081a5153e2a745298aa1147a299453b83630cee0df40b84241a1862a1c0d28b12847b1e6417f888283db00f49294115822a00140f0802b067e0d141a481ed059e51449b4911725f6155a0f6c00500ae04543728345246607b4a644115822a078210cd4292655045608a826504c611da0ffc58b2509045631583450229078602b80050e7e07840df81ff298e08f4313821883ff078402b800503fe357c10c94c70f3234a40b281f519e907fe0f08057000a07fc10cc73d0e7615e444794c683ff015c002802b03fe1cac69a41ff83c2086402b8005005a06fc0ff872b0bba356401d8241049e1ac435d86ab1ac635746b284550c124952127c03b0482177465386251aca182439291cf24aa359c42885f92242358c32d931884831a3c3128d650d221c946b185f91acd0866002805703c20864367823c843309040fa8218848306fc20483f5080236a46c385c51aed08660df8cf519fa0fc41fe8cef0b8a33aa0f0c0570c5e00140158211000a00b4015833f0e760d240f094d5042e0b343724217807e043a0f0c005047a015e02b820d03c107ce0f9821716be19545b142178cb6195c60841f398262d9432c8c2483c3015c016800503c207cc67a8ce70d6e00ac39e833f068a0d240fb821719fa509c93882cd0c36187493b82ff29ce141a10bccf50e52339a0f9cce7048207dc67e846d275e1c7467f41e180ae00b435b80050e7e07dc0f98607075e11b4120828104f24ebc0f082171ace354c6e98d9b1b7e0b740808a811506195c51c42178482085c0158349067e) (ReplayFast.packedGroup 6 0x15bc2d089150d72154447181510b76411c8c98571234a471237ec2f51e4a243a285c9af0a16269a379c5970b71142e37989990b421cdc26483a9074e142c47f81810b261f2443f8ecf1329142e37b85a107520e948c68533221e142c4a7910111264eb2379c4c90aa24634373c1a511fd1b8e413881a8a2b0ea41d286f70a29137e26f88e28db7165488a46c3a76a1d648e246b987ae2452359c5930b1e2422353c65526191a4647f876712551a1e32a8d7c8cfb0e8c1d486d70b1645a4995456f8b1615ba338c6d70b1613ea2b7c3a307520e9c39b86d71bf615ba2afc36523011406280855f0a0507ae149831f27f607ac01346698cd2409c1f490528cd310041fa90088c4f0e9c1d487948c1301c4867442d808610b48f74139808a50ec09c45d984ca067a2ebc353072917562c28f3124e9173e222859903da139c1a2833f033e004c0c944e789ce15f22b0c3690ac1171e26186ea8b8b130c33845bd8b7a04ac0978b248b7b2bdc0968c048023004445244678022119a208c0110821091e0088246898300442e244b78022189a23dc0110c110eb6008847a85f700442de42f58022175a16fc011075902ae00880aa8027004400942db80220bea158c01105b50ab600882f48523004416f426780220ac2132c011055908f6008829084370044132421780224e120f6c0110479039600880e483c3004410d41dd8022085a0e0c01103d906fe00881e082e300440b8410f8022043a013c011004d018603091f881af0df485a4023a74e4cb200fc36d2649006610a93e68023006406b80110046007c2ea85c704f619a40da85db0de502de05b8599037b038422740d78022007c00c81dd01de17542e785c7037e07040de80e1221e4ae4998868d0672199c06b872b016a092206bcfad1da2426c02e861104a6035a0eec0230032007c00885d50b9e171c0df80e125724cc41c5868d04f619a4395889f1f5a3b44129909a836b131c05b9396827f4ae43b8401980220a0400f80110baa173c070910f25721dc434684d10031008e1408010803318a400c8023093e211428f90f6803f0a14008401b86c24a4432d8f7280230044141813e80231e3c13381b5002206bc1334011898212dc2cb813f04ce07742dc86b70b2e48844d685330b9e171c00881c10032176400f867d11c61b844c989970e1a162c36b859b0dee255c6e9836d05960dc400d467d935a173c2e3801100321764044898700fe19f497d86e1132625cc38786d70df239e233ec987135a173c00c85d9132e0f7c38686f71cb239b41f68e4a898312dc2cb813f0b6a1aec85e41dd899e04fa0e1cfbb1fca0fe47e8413f84ce04fc0e181af1341070e09f82670386069448e41c3827e0da41c090e303860c8c9ba41c38b8e17644b586e30e060c646b3839f1ba906b633993b4827f04fc0d68267036b06bc4d241ad84ce04fc0d681b1140506b61c0813f04e2254c13c8947042a171c2ea866904ce004400f81ad142a1d9c44d83690bb6030c35987091d8106b64a9837d0cee06fc0e191a9019e4f9c3e3889527aa1d444c086ed06420bfa09fc1b5035a04fc13381dd035620041b786e70ed907760d6813f04ce17542e381dd129a13041b790a50cce263447486550b1e027443386e71359130609f84b78db6099a0eec26b035906d609f826703ba06d442588fd06c6443c2608673096d1306066885d096f420c2ed898c83bb099c09f81ad214a171c2ea8667035e263432a85c70bb2264c37081dc872f221444587cf0f0e4a3213ac31706ae432c8a4832f1ebd06b68da813f84ce17542e38011003e09d41ce836506d20d9c0618669221e06b488c80cd091e04fc12e84b70d8641d209fc5c70bb2176c37192b10d6604fc35c867d1d1906b61b38011003e0da406183650b8e17543348397035a09721cbc5c70bb2176c37186b31d863b0432b8690835b17542e7868d0b8e19a4361909b035a215213ac5d50b9e171c1c082711136438c346800504f219a42bd857504ce00440d0819f04ea0bb49ac86b31a1a195c38a4275837e004400c81bd003e4d0c26080c30d4e4ed424c9199082e105410883212251099e13a868704ce22dc1cb839b11e9099e343830704ea1bf41b9837506ee22c445388e5223242ec13382f722711bf646c88df06ae0e441ca87e72156223446f8357258a230c85288a10cae23c4a29468784ea2364464868726ea223445b85c70bb222b437186fd111e0c5c6b38852911f22b446f88ef28ae163c44788a08d0f09d446c88df119217542e380110382006400f8339067e23dc33488a10cae223416588ad116e237c86583930d0e1bf47f648f791920dbc44648c984ea23241ce839911eb236446f85d50b9e171c1388279114e19a445086571136438c68388e4919323241b293ce919309d446c88df0baa171c13c86691142195c2e385d90dc61bf484f42758506232413a88a69193237c45b8357063645943f390ab26562322478c58b119123be46f88ad0dfa23ae18b89a891d307040de836f0491238e2a885b491bb1bdc8bd8541188506161f1818491a7161436c91630fdd197618c86d9090622aa2f4c00f0016055222cc4590bd2072c9a9865c8a6b1374a5b43af8a6a0eba11cc02b04710f262cc83c88903164424040398072344a468c3f31b5523361fc8d8a82170dfc08548c78ba6))) (q (q (ReplayFast.packedGroup 6 0x12d44eb47a38a1614043d181a51f06240a3d1c6870a0212a40d28f8312111a1e3438501034a0bd44874687834a1a1a3a4c58d05ae14cc1d183a9025a13f2343c68705ae14cc28589030e92103440287f30eb72494338c3a3075219c23a4c50b0d0e240c2ca8501094612d4999891e8d0f0bd4280c2d70a6606d428583a3075226244ca8501134e162c36b84fb103e221434389a30e9222e425481a5131e23fc9cc8de312611d260da82d7132a269c2c5853307520e8c36b84fb103e221441287a30a021d6c4c792931262449c47f812d06c61d240c5475b836a0b5c4ca89a70b1614cc1d483a30dae13ec40f88850eb61ae447f475ba64a0d3c79246878dae162c0da850b1312129c25a898f11723b3c3a288ff069e4c92280c1b505ae4bec4ba85010a3e148434389af0e764cbc88c934b0b5a484a343c3a50df240fc2d8905a8a030b5c29981b5132a142c4c483a3033a067c31480e901c60ce445c81a5081a23fc402859703261fcc15681290a021b744ac46458b2a13642da42d78d0e0bd43438597036a191416b88b88c8b1a1c2cb85b5099e06d44a2898f0d0e268c4d381b5221e253c2cb858f0c8a4b443ad834f126225641288193278202b409981dd04791d6e1ae86448dcf203c04e845e8d0f06d434386e70d0e0694343894505ce142c481890924fe247c3ad865512491d6e25483a3074e1174405886527111bf6a2285ba8d0f25140da850b0dfa2174343875b11fd1a1e4a286fd10ba1a1c45489e11256285c2858855138d22a63b3909c8d0f142c462889d0f2a1a1c470485d90ba227c84e85bb099e236a44fc7690ece284a42ec1b5134622e48e689ae8dfb1bf444f927f11b6247c507850b213a1da44f4885d0d71227e0da850b11fe26244d389950e13151c35c46fd928a06d428586fd0e121d6e4c4898f094e1a1c4d34709998a142c45f92fb221e22cc454863127aa1be42a7831318851bf60da85fc8d6706042fec89d198a23fa173c6b3124a16444ee41b58bfa25140da85330dfa0b9a313c3a9074a189a2fec1b50eb506f62ed89dc836b1c240de81b5116227720dac1b50d1e17f41c8876d0bb506d60da8709113e06f44e581af016e232a0dac8c3141e232435881af036a2382464c4d90de5230e0de89dc8bfb06f42fe89dd0bfa06f438488b19396227e2a3867c8eb706f445845fd8bfa14cc4a245fd8a1622dc2fe85c48d134edc31f45fd8a1622dc384889f0c624aac1d183a5128a130c95c86890bfa12d47fe875b206d22de88c849728cd227e26192ab0b2a227c2da47098a1606f44d889450a661c22458c1a7121122b60ee819c914f00142be488d895210320dec88d037a165c173c1a7121d06f617381bd23b227a2452c36f222602b40c980bb08f522861d183a91f561b7c8b4488d90f61bf40d782e7231a21ec0de888d09ca17f243dc54b0a16153c4da485d8a8e26fa173c2e710ba14cc4f7867d142d217642e887b2659227e299888c90f714cc0de8763111910361d183a500fe103242ec533037a2232384c9c30cfa26d22fec5fd11950b9e29983770e120b9c18d81a7035e243c465912713da24e41ab889a85cf0b9c0d785fd8cfa2382173c6fd01de165c2c4837707460ea433e885d25f61e3418d8353130625541ca87e50fce0b9c3f9828d09fa17f44b846fd8cfa1bf2384c5330e1221ec33e89f690f714cc43d489ba1ba4a42447c3c50786002ca4b488d93d219f4507485d8dfa21744a4487b8e12278a42ed12711c1204e31887c1a1d24f523cac4a7095e22fa0dec1bd034e24943e087950b1227b23e0c1bd034e24942cb8809102642a43e0885d129219641a9888d089e443c070895510f62382446c949013a4a54887895490bb165c1b79113015a064c05d847b075a25541c78387142e4f544c147958a16270c25383a3074e117422f8659013a444c4a441bd834e142c1d183a70caa163c1ab92c50f2a221c407845d08c6129c04e8903117e165c0de440b8c62102a343c3a3074e1a1a42ac65507460e9c2538d7c90a71544381c76d0b751bf60d389248a17142c95c87028a17142c37e870309c20384429855107ae42b2429c50b06ee1c0c314814310a64de44fb89e312f219f499586f90a6621fc9d9884490a716848bd86c10a291bf650b86fd13dd212e2cb836f2226200623381928f2b0d5c2c786448f1f082c104843e8e130ddc39547038e061c24470472b87520e9437b917b0b424ffa322c3a3074e12bc32a864525891c0e3818709835e142a381c8cb0a161bf62a5867c8a17142c38188e10e121bf44654703998a1c0a313c6271052143238ac9cd252624ea386d2910cb6221c40784628e131c0c28582f507024cc444e47038a160e8c1d488b909c2265438188ff231a449c2998931134e162c1b086d722d23c92381c9a7132a152c35c89948a17132428587030dce142c26487030b2e46344d388e30a66446485d8999132a166c4ac836d261e119c128470387460ea41d2876709b61bb40d292b10b7615fc2cb890f0a66154448a8d390286144441389250dae206c27d456f90521fcc27e450b8992142c2b782f5034a24922b7c1a50add1bf62a586b98b260e8c1d48ecf0dae45a22b7c56f05ea24aa2b7c56f0ad20cb437e887f2152209c17a8d39028614543d3891502a223ea2b7c3a505ea34e448786d70a96) (ReplayFast.packedGroup 6 0x206c27e812905aa063c1a08347015248cc165440d8b420ea41d288270f9214340af8332832f162c09883a307520e9c19b893f0cb611d44b3836d261e0654094809d09fa065c231440b826228142cc840b11aa4c941b6859b12cd102e0988a050b1616841d183a9074a06bc4ce921f070204a427e881b104e4e6c28642e782620b8c0de8505081613ec20685a10e720e8c1d487c90c4e206c17344fb82620e8c1d28d751ade33a42108552881704c417181bd081610362c58a04881716841d7c3a307520e940af816b0ade1432171c1bd0a0a04c41d183a505c6102c6ba8d6f0aa610841d78ce8881706f4171850502620e9420585531b0a46dc1d78cf2881706f417183a506660ebe2c083a307520e940af816b0ade0eba199c3331b0a10ac67643338826105c67942e38b021a1a16bccc511c106f609881bd05ae28240d881b306650b5e09882d705c624640d988fe85c742ec0a183a507524cbc3768511105242ac3f9813107460b8c996899d140a09744ff858b06ae235427e92c513a204a450c42e3836206cc42e42d7a176050c1d283a9265e1bb428888290fe614141d1840b0362160427e84fb02521b3c16b92b911390b5e88c90bb25320b5c90d41bd82620b8c50489192176446403681bd0eca102c50289ff103e162c45086d7110a259c3a0821b0caa27420dec131133a06bc0de440b826219c450242e3836206cc171833391ce33144d742e782ae13f2171c581036616740d8850507460ea41d290bb2232050c1d7882922021fcc42084fd09f616a4094812f0d9e1d6c42e87652436487c2cc82d712da12ac4ae42d7811e01b416885e906460b8a0ded2b911a906d6098867d133904c643d8131037a0ccc0da840d05ce0b5c4958597054a487c04e81290f2a0e8c1d483a70dcd0b5e16b850b0aae103489f83330df904c617382d70a16102c4dc854708160b5c20681bd13f627dc173858d066606d41d183a9074e176c9ee89cd13ea195422e880d1102207c4b2813109f9102e0de8333081a142c29b89c7227e46a42058533055114de1738537081706f4205840d23520b9c1d28d390286163428583a3075244fc26d88b70dda144441487f309fa123c19981b50a160e8c1d285b91ffa16540c491851d5514062ab85ba8817103466281a511cd06f6173840b037a06042c6840d05ce34e40a1853b0a0106f619985db081a1a440de82f5121106f60de840b0b42103435c8809104e0bd420682e70a160ea41d289030a6e1aca35cc1b5081a0e8c1d3845d08be195432d809d054a247c13f88ec8d231a4420646b38f4614320dec33305ce16242c581bc88170b5c20586b31229102e17382d70a1620944dc433385ce0b5c28586b3066622a44dc4333836a1acc20582e70a161ae448189250a6e162c19946b9836a1acc20582e70b1a1ae2205c40d0ece0b9c16b850b13f6271c50b892b113e14dc767880508151ace17a840c836b103417381b50b1a162c348c2f5124906d620682e705ae06d428586b30ece1c244fd89c7113e285c29b84b5094e19c436b88e713c2207c94d88851eee1a42384c40d05ce0b5c285872b137227dc38487488e570b9c35cc53906671a1c199872a8d67128c35985b90a1616ec29982e70b2e270c35c89028d67128c2dc82e705ae165c35988a9922a209638489f68d67165425185bb0a6620940da85970d661a1a412c595081a22a44f093dd104a331446248a9894e12a420688a9198a239a454c40d07064f7499888da8d67060448484a90d6510360da82d71332103447f818105ce163409683a30a16262429b83a909fa206c3e489af034a217695c88b88f930ea41d387390b421f22206c2e705ae06d44cc850b131214dc1d183a910ba103441487f309fa162c4d3440d85ae06d44cc88a9135e1684173850b131214dc1d483a50a1a050c0a2840c9153217417382d7036a266428589890a6e0e8c1d483a5071e42ec88c81431096269c498858b06c213f440d881f104e221428886ed27164d244d1485d8b2e0b9c0da8129025e4c3c4ac4805a1562012173c1b505ce26523cac5db13c10b9e17389ef227e1d9c28582d70a2b155c2dd848f23510b9e173885d0f2a0b5c69c82f50286245428a91011126443c9d688f290bb06d44ca485586321cba3cac2d70b421d2617a8914881b0ec44ba42e7836a26543a485a1030e06042858d3902861e5428a857f0b2620b4880880711260b9c29989c310aa238420684a3096a4ccc50748558f1a4eb44aa42e78afe16d426182e69057331446747a3828634e23cac73907520e9c2d0882b0a291d2616b89e28d0f1ce41d483a5074e168437b92388a031ce42d0862685af140466282d70d0e232c3a4812d030e14041d183a51a724bec28f8521029222cc26d88e70df2401c8be8f048e93140466286870a020bd444e46e78b12117c0cb84fc88170e8c1d2840a8d0f0b5c29986870f2a1b9c3a489cb081a20143f9867113b91d2637387950a020b5c29983a3074e1d24206880510161e8c48782a5013a117c2c789ec8f470e8c1d380a10b22117a3a4c50105ae14cc1d183a90b121e8c41084fd0252370c3a4875a8f471b9c3ca82d70a66201c20646e78f2a1a1c28082d70a66142c1d183a7136226d42c489c3034a19c448188210dce0a923cac68701de142c3d1882513621e544df48258952)) (q (ReplayFast.packedGroup 6 0x65c8728c2e8d230bd41898319185e2fec343c36d0bb1158e17a859706de42940c985d918d204a441c8c2f0b1e320c267918d0a661be463983130dae20446ca93db10e102f617182f5178a06d417a8c7f0b2e158c5bc92d118d2176c222876d07a61cec1c78217017a4bcc8a0912d2235158e17a859706de42943d0819318d2027405680bb0b1e19541d68867071e320a171c45f05c6158c0da42a7a1561cdca2982a722c1158e0d78c7c854f158c153467d86ea2f92338c1af190117f622693cc8ac3443c57642e388be3334171856104f22e522e7c12f1e2d15860da873b034a2d1488781b517c64b442b08cb285c7117c667910f08be33341c081b517c60df42e783690bfa332c33b82e3172a42949c78cb28bfb117c6668be30b9e06d413f836907022e54171d2d105c632ca2e7c1b5034a2d122c0c54d08f70c64469405fa6ae017a231d2330435117e0d881b5836a117c5468463157211ec55f90bb2232212c2e7447b88be1d2c23d85810ed911ee22f8a8d08f6173e0d38a2a88f7160455d845f151a2af42318ab906ae06d41b7859722261bcc8528193017602b42518aa508f621f433b8a588b0309f40da44638b02117e13c81b48753152c36b84831d9d073e36b81ce836b2af40da91b5151a290c2c08ab908be1d8c55f837706c2069c18d8a2b075217f222fca4306c2069c51586f309b21ab455285cf019a29ac55f831506ee226a205c6d911d506d65218abd05062aec0da91a905ea033c515882310fe1f0c22f8abf0ece102a22fc01908bd102e52182f51456096453586d902561204205425987021f820dacabd14862ae41418abb1a1221fc8548463157e446485d854d035228ac2aa81b5157a290c1418abb0cae342455786d704b20e7c442881f154a19b42558fd90d0605b42b2926484b32af452182831576195c684887f2152118c55f9119019e221c3c187c3019a44343398a590d32096410a88810962096c535849706f21b642f086e520b1189e6e185970e7644fc26d92b1090e4af42be45fd94d6261455745d98b2e09440c980450b990ea62cb836d261e094455781350f1617341d445cf86da09442cb930f026a17349ac88bb033917361c3919d0bb116060d98a8c8adf3c942a9d0e724e9143609785cc88c7009422fd10f14b1102e2ed8aa4875f1d9c88643a98df229f21d3d34b092e47aa1d1c3890e1613ea098c5ff0785036e06d81a901b604c41d181a71339087e10f8264874704c41d180da874b0e243828760874733140d288d485af1dd412e40db85ae04c406d854b13c9068e0ee81a2815f02bc05e802680230e3c00842e39066065c0d042d78a9a036a0dec21501ad06d62cc90ff08ce487a0cbc0e30b9d036e0cb81bd036a036c17182d685cf03640ce850d089d0b8e1d382e70b3e06c466283812352067c465814905c622bc1d1813503d90e8e1c0923311960b8c457821b118a46a42c283a3074a486c205808f0956129416d88db117e01241eb947d20110b9e1d3856f05c606cc0d8895911720db42069325131e0b9c0ca818f0ae604d431342e78b0a027405a82e712610e9e2cf8463139a278c2c283a3074e0ebc2a985a9107e202c3f9845f0a6e0ea22a9c4ad1055118e231929b075d118e0d888ce875f06cc4cc42d7875e0b5c06d43af8aa6036e0da81bd032e04c44f8813107460e9c5028581133a0da41d7893f23520e040cf89e50b16331446a84630326486c2cc809d01b62742231c58b02620e8c1d3812908ce0ea487f882113a2203c32d80a308c50ebe0988581133a281409891a90702067c4f28149214a0ebc09888a10a16259a2c0c131140a06bc2c088d50bfa24fc1b780b5066e27940c7857305c6259c09993c10c4f036419981a103ba0d0c04d45fd86ae0ddc09883950fce42ac94880b713a11606098830f25f625ea1d4c3a30752162c27e41b5837a065c09881b5140a065c0de81b505ae154e0d989a68a6f027495342d783620b5a286c0a903b906d609881b513e227ec2c2850d13320e0c91989e30ce21b5c450881f12ca221410d915f0e2a273432a827f13e9143633e89e2836b06d428685370362239a29bccc5135e19f44f7450d836a143495c858507460e9c85d91190a6e027404781dd017a02ec462870d114514de88c90bb02924bec0f685850a6e486c0c7836d0aa615be0d989948aa719f445089588a6f0e8c1d28129009a04d437285370dae406c28f90048a6f25dc4b0831924f914360d881b48a174f040f64301871e1c2c18044fb8eba1d843408774836b04c450481b5026213ec9ee89fe89f704c427d858b13c913ee09889e5026219c436b881f110a378c3a0893f0caa42944e84475a1924a42206c4ef029204cc90541bd837a04c40d98918837b04c40de891888170e8c1d385a90d0620fc451880b06de4b4c22f41b5836a27921d7c1310b0a163c4e8433381b20672173c3a3074e1c3206dc65b08c6203440f867081b3036c06c802685c7162c450419b81b6066a0dec1b10bf9065e0cb81bd036206cc4ca8cc511950b5637b8854837b065c09889e4832f04c41d483a5037a1ce42d082e312320b9c502858b081627440cb88d5075e06bc4ce8381033e050c2868627105a0ccc403888d1375065e098840b13a228142c581970aea0b54450896685ab37141d183a906da51b4a3a9187081a) (q (ReplayFast.packedGroup 6 0x35a42cc7770a1606c45308a3514be4bec32d8a4f1fde295a3dac1a9036228723a7ca49147228dc3bf8a408a6f0a0c08344618dae196c2c186830ace1594230853724c91ba62cf86e90e9d1dde66281068cf3196475f46758cb6335a2fec37d0e72305a173c2e715522ab410a838315560b9c68488870f7a216404e91a915464bec44d921b026a17f22f5cac72522291a2d3cacb2522292a2d2d1ab237d166e25688b28abf157c05080a31599157e9828a1c8aa719d451980a5149510461a98357171d0ace18d82b2874f479420842c78a3e0e9a15dc2c7057512ce1b5927889630dfc2af44178a76166a1c2c37b0961013e20b804e83d30e140f440398bd600e2053c579014d089e39b822686630d4c19844b1828a19e2252c3130eed0ee61f187b4820f06cc08342e78a1628fa0ebc37506ee2f72083c10703ae12cc1738a8918b212c463684d718e231bc07091e9185617540d48bf706662c52173c10703ae12cc25284ab18c6318454384d701c231948f48c290baa0ee41998bf483af041c0eb84a3036206a42a98b1505ce2a222a9c1b125f6169c2d284a311920b9c2858a9314762a5453a855325210b9e0708629113a113c0a480b105cd23260d492fb163e2c8458183131b2a1b5c58b41d7a572075c285828883af168c1d184d703ae4cb21dcc1a916250ede464945c80130ee41db800891ab0c3c23a44d7871e038426b44d389a63cb226bc68109a6135c9c548cf825a2fe2083c1b3020d232e1a9916488eb0d5c23a487d8f0e459235dc36110f90cce2068333016202a406c88ac866710341a1833303ba036404d4107a5f61aec08381a91192232c61b8c8f01c24cc431483390292053c16f818f0136099c63d877f1805232e95c86ba91934ae4590434386da04d40c741078d7651643a585a30ede06a408380e1266218a419c83430292053c16f92c7031e099c40d8813064a4a1a083cb030a9a041a35dc1d70a1606c453a8a890a9a160c0838a95019a4cb43259118820f167c0834605973e19545d044c183662a245498a9528ee28ea04dc1a10686026c2274411a35610420ebc50b051251f4a2e850b05121aec35588cb2326112c19288c90d6e1ac42d193590ede0ce49c5919b0982226c0eb821100861b9430248cb87ae168c45b876e9193142c14486bb0d561274796844d03420ce49ad945c918b1be452748c38c3a14a245ac37b116922fe7ee907a91730dfc46b48b586fa293a459cac909562ab2458ce5b1ea6056478848af8c72043a454c61707a9229615594b2914705947a648a19b8a527a44fc5c321dd22761eb91a69137067c0a481ec911b0e040cf82db012e478a43dc5bf249521d69ec818e90bb147c8d344f58af64ed4002423180560d9c11884f4909310241fe8e30853b052414e424790924cba0edc1db048d17fe1e185ff1169049e0ee8126874f14741d34855888a131424c48498a4242ea423d2fb16052106021917e892312443c9482d87ea41fa415d317145204ac53440c181824d1a412c31b281511fe1b7819281831664060844508fd20863bd9185031d14363f9850c90370c6c189831917dd204e8dd8c010dae2fe2315c545156d0cb6196862a8ccf1b5c27f421d843a199a15dc02b057502ee97688cd12d23ff2056c0ad01752036896803f087519a67de8e2d07d23f1a332c6690cc902ee05d81dc896712cca34409b8ae6026a3cac0ad0f291076035841c822b0d0c919811490170e2c0d0819f02920392404cf25145120162ea8a208a87150c25585830dae19548af8885110e222440f880f103216a42b3856508c24a9493247dd8dae0c4c6ca450b84f2142a2feca790efe299a285c1b10fba06cc97d8a750bfa2a4c545877f0a16298a2fed2fb14ea06840ce8343151617f40ee93c11526298c3bfc30b0efd1fc620693c1047a07b40a781dd022a17f2285c40d0a151f7613c945c8f9319cca1747c58a9a33023d1d18f042d17be33b8812805b00ec2f7802c8f43005c1ef47958176009a3bcd10f178914362a5850c8d931b2409184f285671b7409782b28ecb320c37c8c2e8e1b1c345cb42eb85d6224a3afc5c322611d7633b8215117a21fa3adc31122c919f61bb867c8e9302bc87f44b78b321cec25b472b871e1bb427d4715896a4f9237ed2bb0af9002600486fc8e1b1be45b5470996162d2a11dc23104760d32383cbe50df253aa338c707036a19c438382e3036a069417a8b488e0f02f40d781b48da3165c45240db81b61b4237ec0db0fb91b9e06d88488d73036c423400981b6002234cc0db0ef1191606787f081cf0dbc2ec40bd817a039c3224561a642496c88d40e7836a069417180e70e0e06d40738b3304fe2b6c968856081cf0b8c34c82e3168e1ae45a591a9019e443c57686770dce2b6c1b08657042a006406b80e70f891b9e2ed910f128a111469c85950aae2cec36b86e723ca21d47fb857d0c921a3430c94511b6a0e7ca6446e7898616542e28413251e091488d46b98ece176a34ccb47036a2ccc8d480cf0d322d2c2b086b38cee1a4234cd1a9019e44fc3b386730d22443457646918caa12bc43e869906560c9c8594645817a06d40d28b188ac70e243b1875e89b346143bd9140817b443c17182f5036a2f1405e82f50ac62de41b092d118d24aac26c864519060bd4348844518e6155c3c583c90df2) (ReplayFast.packedGroup 6 0x110c6628a791b82051437f889322024a2455144ab836200242558cc5155512ae2558009098206c42698cc5221e0e042cf8a5523be22448558d09147e46a40cf8aa301c605c420b93c114cd134e06b84428957002425581b1198a2aa2260ccc50a6d0cb66e08145065912ae0d98009095631c40d88287155912b64499101251112ae0d8859f001215341418c6f1512319c3ee9379185511ee29e859a88a306cc228445f94f2027c5b34451801206a429b8cc51629110e6628670876f051437f928885371f6494441db81c2134a0dfd379186904de18f93c4816b0dbc05a81be801306cc0044107863a4932004c1b103b604dc004838f01ae0a6c2ce853d0886041c549938b127a1bb423d8a62826f002485d81432232160c06b85a3076e167429e845106d24f743368555198a15143238da51b4604dc25585eb158e2acc36b887f110a13ac93041378b3a160c2d4905f0d0620f42478ab5104e04dc9a54451876e14f42ce8009035233145188a1b0d0612ac9ee8a2e85cf09a417343b781ae33140da429ba57206d2148ccaf198d076e004858301ae09e422883b7278251cc22f8671151616741c79119217648cc0a18a9300462a4425586550b5220f441f8827215642c43a086ed0d9e07b4071934b0536076c148445f80120edc9e0836b016a00440c7445184f2035c221867114c62a4c20b8a8a88874ae400443b783521d2c1db41bfa17644642f481bf031d0b9ea07934a8517099485d426b8dba512a10fc3290fa61ffa004c1b30011014e10f821280130024029826b04ff06c454a410794762a440838a9284d706c402980091516035c2d1855501ae002402986710dee13ac1358a3b0e7214f497c85830b461dbc54982e7098236b41b0878b110a22243cd816d103e1142135c1b10b06035c00480530ce214f497c86f704fe2a4425586e90cee09ac528427f8dee09bc5288a8b275a224c8809289028605140cf838714e9014e004805303620a0c13f8a4b1166035c338859d0a7a1a0c565427f836208c41b4827f15922adc2a18aca84db105c55b4231836206a451940538012014c06b86710a7a06c411882830c8e0a2c13684ab08be2b1c2f58a47221e0d0c443836114ba02743de929484db167c2c185a9107a20fc85490ab0bd600948878a350d06297a118c0d70ce206c429e859f0b0609fc22193c108be16a4136823088bf0e042cf84ab156613ac8d4819f01c6050c13285d31b820cb637f8f8684630da441e883f21521fcc6e0832d063a0a4c3668875046204a416786cf21aa295c0128ab2888706c406b867104fe0a2e29e859f0b06110c2d4910f0515110e2558441158d0a2e41e90a90516297c0128ac6851720fc855883d2152110c52e828b1499110e012844194de105c559432d8ba6009452741198aaa4212029c0090232014c0d481b1143628c4948887f221e42a49d687b4823309fc08c84ab095a06a4517411984fe014c29e859f0b0616a441e90a9035206c4517802504da1ed2029c0d708bd002606b82850ace169c66292f91906323429e84ab00122e043418c8e80134be4641862902864cc419c9379186e03842c184ab0b5220fc85587f3107a209c4d580b5065a323c0c78c7b0ad611042218655258a1d040949177216213f419486d300a61c0408c8008865b42ac6478c7b258a13ac19645a78ace0a142c180d70b3e33149bc85a709561aec29e85a9107a42a40128dc10c551aee3bc84ab0b3e160c2d18025112e20641d585a88b4f174c63f8dc10dfe05144499101251231da2b3c567198a06a459045678b4e14f42ce82850b0633140d48b1d095616a441e90a91b82159a315d10f1761169e06b8cc503522c622cdc6f708f515b68878ae48acf4de45814537835206c451344618cb2322a06bd10f01ad0b9ea508a92835b28840518ad0820f12ac34140d7820e035c0d687770e9606a40d88a55144e4f74173445d89061fba0d6c0d7020e1ddc22e836927ba06b40d88a5f14ba150c52b41ad820e035c3bb845d0a164f7433691a925f60e0c919886906d2160c0d886470a9a151410a81ad15060de444d80e308c2099c1a1832303a600f416693ef215e17cc363446186262ad453886e522e60d64146812f0a6d06b608380d70eee142c22e836927ba06c42a2854d0c8e0e0c0cf814923520d8494888870f06118425586bb035a4e242a1869d0ce6027454c862f0ec2486c1eb889b0a4204d44064461a522221c40788850f02207c8d492fb1566174c3bf86d708c20c4c44d8a6f0e66128c4be834328da18bc1eb803d087115165248a470a86290222ec1a9036215342858a1b23520e0c0cf85831462196c9488887101e1e0c9ee889b145e12ac35d93890d061a743398a250ace18bc3b0808507ae117429083b3087514de6de856c835b12ac3f187bf2529035e0d680d7035206c459c8aad06664bec65f8c15188a1dfc65841ad81ae1ddc97d859f036229e45558aa30a8a1f7206bc859020e14dc06b81ad23524bec1c081b1198a142c56585a70c56166c3238ab7150a22243f1877f013a29cc1a1889a835b0df42cf91a903620da4662850b0c8e4d642b981ad0956421a0d6c50b0b3e2b1c2f58ab3148e21fc2a290a90d061d5425181ad12f91f8e2c188190fc64aa206bc537020e06a40d891a9019e33142858a2f143628cc33b82150b3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c0128171004606cc0d88a6308a20da441984b682e3008c0b8802483af1b5c57d4171804606cc0b881b114e6035c22141718362298a06bc369088d00960d481b1143d008e01292b9046e09e401282370362035c01181a91461008e06b91192176038c0b881a92232033c0118a1b059628841b0887f06f20c4c3e191b90ce64d2c376824e82e30d9439d8293063a12c40b8804b04d24d341d293f881af4464071838f24660d9439d80d7288e099c231831d03ad0b2e50d8d09145d093e3c58a28846f00942d184dd0a16517488c80e3071e48cc85d836b0e764f0413384fb049e07b41658171031e4d54a158237220e382a26ec0230511102e37b876486031bec54240b985061daa012c1b30352102c66284ab003e2c842cf8b1f0b0a153426e8b1d004a224444b90ab103234242d48ad3094602e407083a706021bac08b87f923561eba26ec01f164209f4569836109ba2c649d6889121563c9458b44dd962e15342cf87dd108d102e0d481b3081511ce18993d68817102c239945d0b3e13740d88a930a9a4bec54587dd14e9137606c859906fa19c40d88a93261e2a2c09480c488e7102c13f446387020d948d4819f2466038c133921b08e649349c940d7888e035a205c38101b2102c231850f0a161372287c67104f206c45188a1b06c24eb444890ab101113760d88a3114360d84514856f2959102e06c838108c6102a223c599243e0bec0ca440b836228ca1c9c57b088d0d6637d8c56861304b455b430181c24852150c3110541004650c8011009a1a8c29a42dd89ba0384a0241d7871e48cc85d85e905ba44641b6944903ae4dc2173c70d0df62dc2153ccb50df63112151c31f06010a8637d87fc845b2adc6e08a7a844f111446041d78e76060c173834c82331b64397886f10e2209c855850e80370a0413d80e102320a146428bfd16f6006c643835d2232322405b910f26f22c6c5e38c310eba208a08cc119003602dc3f14119862e09ec887801b016e0d4408c8be922ca1f943e190a90fce2e6c1428cd1169e060495c8cd5003217f49ce80cf27c1046613d910f050a006c0eb8309044e08b405b8118845b4de45b6411987260c241a8822d023206049bc8b0c845b4de4a2a4227a6f2313a0ebc0b703ae2d6c56e83750b0e102a0ebc351044e1ffc1ba916503ae1f9a113cbe706ea26146614119842a195c39b811883af195c10a82a68233046415082272581046639b92af054646f4116401b8502006c13d8273107a4de4a16401b84e60464142877104f620bc9b08dc91b8e075c18a8b7b18d62f1c6448c8700360d64948821506fa189a0ebd3610eaa2e3465c8c6b08222f6c0eb87d7042a0a9c3f3475590d233546688c8717d20ddc9bc875490d34d841ae858f10d21d1c43f888b0f0e1f5c5bd8bc7190a322439a8c3090d30d742c7874710fe222c85487870fae2f1c6428c89273a50e200dcb7b003631aa41fc849107d219e713816b1dd11a8e35186b10199046614081189093219c42484d290cf0fdc20184051c69046613d811890b33944a3283f11c7d20fea528e4e878f01341e34119850a4d8441781190eea4d047f84119850a4d8441782090eea0c9473a8f7102f2046200dcbc7190e085400d483d98422d846078bab08ea2ff2417c27b050a19b2406c2f91ff11d5e08d917c870b0e1436087568fff069c57743b78dee15048bd831b1ce50e162d083b6853716841c286ff028a0a6a2a2c3590a8a232a3f1c1a715f91f661af92ca8f1315043df41df8e7242a43e187db03be1d42194c3290f111f162a087c4874f03842639215074e1baa3adc7350eb51f5e1ca916506ee2faa0d1c44d0345160e1a985828f7f1bdc73993ac8f370d5c18482a725c51d6e3f2875a8ef30ddc70b47778b1e47d23aac35122ca1f9c85592c51736305c6284701862e4592366c76909b6133c36646e99a721b4c8d446538992194a369d13f09b61d9c24786cd8a4216ea361c30d22451aee69c81430d67168437b928922063c92341c5a10dee4b6c9444667a77a4352329c3d72326238a322c4eb0ccd08661bb82188c8718a407086531e5a47248d340a989ca1bcc2cb93310c5203849bc8339089e064c05880a90236077499f86ab093d18ae9df92908c4f4b2443f44358aa210d2195c31127aa22643c388950f8e224c3eb86f922ca0cac19493e70c8a0ba22f5c1330479174e24a934a8b4f238c2a885710ae61b0c2dd459da5ae0cc22c1d2952616232a079c58f0caa1acc07988668acf038444e4545a8661f922a1c6f70b4212b49d645378b7216dc24491e289fb13242a8938289a7403482e83ff1ca10b8ea4c8dcf0c850a2e3b384db227e1cec2cb8627217a4ac424392e481b3168c06b828b05c6167406c84ab001206c485d8a7915562a8c0a186fb06264a24417881085cf0b9c111445181ae0a2c338853d01b200240d88a7914ce2aac18986fb11a50a2e95c84aa81b312ac39d800908a206cc0d8911909a60db4149821301b20254544828b063a4e02269c1b10012035c2d1937905c6066e5338aab082e2a8a06cd0bb033644640a382df068603620efc6ed03bd1306095812d181912ae0048443095606cc63844ab8012110c0d88cc51559110e2cf800901ae06cc0d8844318d22a249bc8c2b1b82051437f889322024a246334443836200242cf80d70956) (ReplayFast.packedGroup 6 0x2a720dfc08f020650da0c4d2b9191e06242708c810a6606fc631878d25f62f2c61a83130a8e0a1464545478df218c4680453d8c52038442e85b8870b1344321838489c314140c481bf0aad0ab6347876c83131aac0048c8709c206fc631919718de31e41da82ad163e322c25385470311138600484d1190d0eb62a886da837f002464381bf09c20eb447143858b720d0e95c876c837f320495c8c8f0686322c3c68bcb18f219dc1c281be86870024643834318f20eb464093791072076c61a8c8f0ce60e121d6c009190e13842b343438012321c27088e3244216d46408c8f0a6631e4275832d037d0ab600492c3190d02c67dd92eb1fa100760048c87231a165c1a18c81095631e427580b1055a00740c98339067e0dbc9989493042d00760048c87055a17341a18533075a005400e912904790eb60048c87055a173461a834319020eb41c7832d191d0ab62cb844f228209440718339075902c60048c7906863204643910f179646342998597001a002c1568c0110261b94058844f2226038429e82892442323a058c009190e165c006800b055a30040588045007a2a4c0978df702023c3a255d18d0aae11142cb83c9032e06748d7931b00ea45dc0c943438012321c2cb88830686130c4a28445000a138c24ac4e725ce0ce441981ec868700246378c8725f630d42cb888318c631e426c83b5095616d42dc8313092a323c3b686f901522a4c254872b00fe3ecc8098e31064a1484a2783430bd64c3a24ac597110600142da9119071e42ec2718521092a1d82255c009190e165c4418c6318f2151c63783b509b24bec61a910f1796128c2678c8b0bde323c39d911921761c2424491e309551cae0048c8706de176461a8313214a31bc2cb81930aa21fc4631877b18f20c94a2645e589921792384c84b21751c062f892068313402c380877b03123c22255c4ab0cda4062355c009190e13942dd86ab10891c0680591851d6106b607781ac8d473c5c78183f11e391a160048b0d035630c22eac00910d5168e0048b51035632222cfc4930f25161e2cb930e8b0b1d9c2dd4331862e22ac32b827503120cc22c0cebd01f639c22b6c56d117e3f747f28723212515b6367883b1fba41f43948fe68a6b4afc5c4450f80122dec6438c6b25a22f1a269c83f0e02143c26983fb202d143e20394888a170024372880c89eb00245368ac314fe1f5c55844ed979e2e945d987d717a90bbe29c82ef27d512ae6458b7f0cb231ba1cbc65706624b5c1cb447b8cb6028c198929080231dd400844479826306c1da8c08860314e4177d1670c890b5e9df874484ff00245584277801231d2118c19d033e0ce49ac41c1861a50ca0d9c00905ad06c62d082ee83531bdc18040d98cae19545ba402589d614e40ff4011801209745474009836606a40e0800901b2443c66280110eaa08c401281b1088e4bec23d867081b300242b681c1001251742878af500222c8406c827716324bec2ea8b0281b30704004850f15ea0044590859f0b0a2c7479891de8013443c25587dd001207040d8827f0ce24bec06c427f84fe11ec0e0427f802209fa223ca1f0022111c51941c183620702255c0110955137616a886f10e242a43e6928b0ea507060e08a31198a2c7a0e0c01109561f7454940eb8d0a4bc40758855098a166422284f527fa0f6c2be80af09da0702255c0d70955004600884dc81b32a2c3bf8a748023004428585a30e561602008c1b1035206cc06c829f0a16168c58f8a9321760c6400886e510261dd4997937b1ff1142e8878cc50362161c2c280090eaa03640d49119019e035c35185810e1221fc37686710f864d2c28592fb0ce614d2384c4171451161e06c81a901ae28c2181c61f0605117e2c38708835b117c0d647898b36233a302c6f70df630da2cdc12b025e2c5a16ec3d309e509de06c860505ba09dc2c086ed28850b763ee8277198a0b7229ec3190f7d0b760d481b30a7a166c590427785ba09dc66281b3053e2f2c647831910261e223eec0b701b10b7616e80d88a5b1d6429646ff86ae4822281c58b0a050bae37f82ea85df14e4177445f81de117a205c74b0815095e1ba82568a8b0c5c2a246458b161912196c5a106591f5e2c5924084eb1b6413a458d8b1a4f4a3dac5a125b91c062998848847700ac11d45a78992169a2a6c3510e0105c62a6941681bb03740b8476580122eaa3aac29f00111c3644691a8872f0d441cb46a38fde287a0d6c1ad160d13e67da8fdb09f23b92230c65b08c118de32b8cbe8a071b7c7d591670a05189e0528a388c0b4dfc00445fd8aa62ab22d4cb211b822c0a2c3c6f70df62c422b7d2fb0ce114d650d8a1d14420de48dc4447900a28c2175c2eb1b81071622381c48a1f0a7c26ed10f0011131e36b84b7a2c6378a164c60517210af616482bc88bf028422f44639b8231ea228d14724c5111e01582ce85c752641718dcf11a23732221c3ef20850cf61a3833d00950e960e9939e859718dc31d810e84d30d9445c41c183824c8a127d45124e106f633b81bc82e3131c967402385262ed2004c1b3004605c40048cc5174500261278cc50011093e662824e82e305c401180d901ae1ed2004c0091781093e00f81a915c905c601181b303622942011c023257205c2011c171198a008c0d984ab02e202dc0d48af4846f028404f8b5e82e3)) (q (ReplayFast.packedGroup 6 0x2b4c16a8ae315c20d5456c821915b64bec568831127e5120e2d084ad250111e645c8acf08f20b545718adb0b4234e40a186f70bb22b44134876915be160416a8ae323be120a2eccacf08f20b545718adb0dee168469c81431b821606449910125122b6223ccad908f22b5497d8ad11a72050c1b2838105aa2b8c2a484c707420c1c570855f8df20dec36b847306531e2c194886e898f152416a8ae311721da456f83130a8e120e8878acc88f322e497d8ad105aa2b8c2a88ae10db62b5c23c876915be19b437c86550006443c9d1865288f322e4264879085ab22e423c876705aa22e423c8ad915c2136c376835d06321e2a23ccad325720bd60d78a1a85ab220456742cb8d821ed2108c35f253e08ba072c261275203920f1c27100460a04489801322b1008e13882810046004c57981a514bd008e011827904e2004c1408acd034a28d20e2ce8b02eb3a7c0ba8eba8047008c17a8657050209e414182710026176c33680c91d82157c52a809f15d104962a082d480471d9c1b0828104e2008c52b8a6127d622143c086d71a72050c35981b525f6293c2a5847280470bd41408279050609c4011866d0cae004c06481a515d62ba42a584af01463aec2d88eb280470e743b3839f07320d8417a827100460a042ca88830ce211144a284c3073a1d9c1cf839904f20a0c138812506921cf439f802b059607142e2841308f2446c89b819f059e0bec0a181e3174e1acc5d741c5805643d48d58625251e3bb410841258b2a220c222857d038a43d48f2934309e64924092834c838b11144a284c30b2a171420984790ebe3fdc0cf402386c2195c2418bcf17c21c54431886521521eec85587470e8622ac2ae86cf174e1e9c01181c48907195c9f588870f061c540d2801315cd11ee2ca928e85eb004c138828315e20a040d28a5c85b73d3c7e5815b1e1504de09b81ef24990b262a9809f16710af616482bd0cb218da15ec6751979063e56b8657166d035e56f8679166902e61a4802b0599004e17a801325f6035c05c8279031e4f74133890510d209fc46b858f122a1984189847a84cf0a1c0c7c3812662004c13c80d70cda0bd448e80b9070248cc8d492fb06d22454434827f26b215d418986d70efe063c46f921b06464744414418f825213d42ec82671fda025415e414d89061d0205cc27905ea053406b80b905ea0b6c32d93dd123a19b40098381246646a417a80e31136063c26382fb04ce160232dc8050fba4b443ff458185f21b942c044c7873e20a216dc0b90026035c8d492fb05ea131c07182db031e219c076885d121e24443f187650cb64f7433683231051219e00982f52352038c263838124664bec133910f0ecb243c481877f0ec917661338095056d131e17a910f11e511ee2a584c6831f00fc01e921a81731d2c17a80b905ea0536141825c802733140a68d3926a209e423d836901ae22ec009818e88f705341c085e9033d05361c0819f028e053487b8147029a1d2417a847b24361e548e885d89053219c0bb816d1be917662aa87c50de20c7417c86e51cc205ac78b447b829a0bd41b48467032a15d419085d908f6099a3f9c05903a917663e2855523460be4372803f1cc205dc7ed4013870246a4009819e884f246418d8427101a05840b6817b04ee4bec47687b510521fcc32288e8884f246418d831911b60c1c2ec92b9084d176639d829302824fec1b690bb2232099423dc0950425109e18d890686df00149fe42df8b1621d2057c4271a1d006e612891f183a236400d8aff05ea2ffc1ab831b1832162c15086d71e4a08645f98885184e0e1c2ec881f217648cc1b790d5028e2d8c094914105be02bc608847b14dd247e60c891f12422bfc09d812d0dca1b5c7944921a5f6247c46c82f50dca206c19286d71ff1247e46c891f0ece2ffc1ab831b18323c944458787034e2bfc88c870916c606bc4658a6f0f1a2eb248fc8d900362bfc17a876c8037069453781a7198a2ffa004c0090035015e004805688db00242364661801219823b9c0090ee50976004825c85f3002417c491d80124d8248dc009285924660049414922f00246264915801229fa489c00914b524460048b5a921f00245f4490d80122b02485c00919a124260048b4e920f0024547490580122a9a25fc009097d240e0048bb89203002458648ff801230f247ec009186123ee0048c5091f3002462948f78012325a47ac009195923ce0048bde91e3002464e48ef80122d12476c00918f923ae0048cca91d3002464348e7801231aa472c00918bd23860048c8491bf002453648db80122ff246cc009183d235e0048a4491a700245b648d180122e6a467c009171923260048b7a917f00245cc48b980122b72459c009163522660048b50912f0024594488d80122bf243ac009167921ae0048a2c897b002425e44b9801212e2434c009158521760048bda90930024577484780122f9a422c009178d20fe0048cb6907b00245a6483b8012330a417c009189d20660048ca2901b002464448098012334a402c00919751ffe0048cd48ff3002456247e380122faa3eec00917391f360048ca48eeb0024648475580122a6a3a9c009180d1cae0048bd08d5700245c145eb913e43c22e6c0090e761dc45618ab114da1b7c6ea4567887216c421d44e1a2e604ec4158f2882232a7c8b98a970222) (ReplayFast.packedGroup 6 0x19843fc8913120e180497d840d026a1fc448a823d03da077446b81a1089a026c1a9821511960d140c687e50afa22f429187c88cc30d543b98141081a04d411e81ed03ba0684226809b068a06342be8523228a1ab4a1743558cc20d541b681408cc319842a5827e8cc34bec330836d0c01198633083558282064c1aa8599035e143a330c27f0cc2241c21384ad10d11c1e5508a6514ee1b0c54f462b9d023a1c1f283f71d061234742450b8ede142a16fc90701c247a447e81890c560ccc16f462b920e109c0c488b306c613ec40680e123d223f437c878b04ed13ee95c890725f623f4474838f2176443c0d984fb0d02149c42a850f06aa0b7e16f88da86ab1fc40a042df8efe09da0efccc504f60b7c464800903be0d54459801f06664de495c88e711da23f4315880c86ab0b7c66281df04f623241b0910f108a208c43f92b926f2203439a88fc85bf069c0ef868f04f60024383837526f20d5416f890125721c5444c42df8012077c00f82df0b16163c47a42df8012077c347827b0e0e0dd49bc83550cae0b7c1ab8747066e21fc48b90a9273a4ae447c435586ae0a7c1aa88d3003e2474467830f0eed1c1e0ef800904f6443c48881a71092007c42e858f066e4de448142df83be1c1c0048333034e4bec48082df066d1c1e004829f04f60ccc0d3835484e70c7c93441df8e0e1a3c662874b0ee223a41bb827b11a20d4c0048273121e085433b871511f60e1c18f842722ca35ac0ef87e48e2b0d4c3ad4707a5721ffa374cf5d1cde056479046939f9e1a4c7f586971fc51a4e7e786930d2a3f82349c6931f9d1b8e79a8e2102ce3f22360c6ab07da3972355c67d0886100c1f58e428887101c20284428cfb2164a32840907e640da08ed227023a51c2312c5710b69114e47192108177189405d88cd08a519d66f58def07f237ca32dcfb91f9a115c74f46379bba0fbc7574625817618941fd83e31c85189671a83ef2001090e18b8c9e843b090c10e46078ae616e2302c5730b69176658e8317168d14f659f8b5316aa120e2a584c6845f08bc6368481045e31b400981a516691206662802288831b8c944422f845e06bc011422f845e4ae465e422f888220fc3a58391045d11060d38b3485970b2c8bd431781de069c08c42bb803604bc59f411980464de401182bb0232231c59f830f00464ae48938cc917260d4c3bc42bb907604669bc8119118e0a8495c8cd6823314ec37b8483061a050c1d888c680472b1c15d801b0db2008c548831702322acc372858b26563fe4442881f064a512c24042bb82322acc0118a91265622143c086d706ae243418d81a70a961e2c51786ed0d0e4cbc54093d71591046608c8a810576006c3bf8ab28577008c548811915021db455982a10a7a06d208cd2fb036a243408c8a2f0d0e110208cc023034e2a42011c90d1a72004c0a18a2f0b26008c00d812b06321b6415d876723e62b24540811909034bec0da42bb8046006c36c8319002628bc0958593057647cc54042bb8046006c36c8319002628bc0958381121a34e497d81b50a824adc56484db05ee0e841b38a4709021762011cab30b022b2469c81430046152c2638a80804716045648365070246a469c8293063a4bec0da80230d9e498c02582cf04ca025415d4023802628bc1b18593121a1d1443f90a9275a008a2ecc5db1551173e18c8118827b13bc09e4581921a1d9c440453d921a14f43748a908a7b24340d38a2f0a6b0db412885872232119c85d440b891a47ac3cc848b26950e1620586051905099e95c8267198a1a3c3b682e907090e9e1d382670a6a449c29e4535874e14d429ec1a7165d14d629a826706562e2410a937918820e9c1ba801f1956302c32b879a8a6b2e24662868f0a6a14f4597876d255a099a29ecc9526f231041d38267065602941888582874f4de41338cc50c521e3434783850292053c29e8595074e02ac303453d84ce33143478c65065608bc61493d5112242ac29e457f861e069c582426784ce443c39543378cae0d841b985ce84cf20649bc88ff06f2160444b826711ca0cdc35582150cae1e6c3a9801f11aa1dd219bc8190b02225c13388e506ae4de447f8379066e42942bf87750caa173e18791f48b0333140d388e48a7b318c62c86a7162513ae18985468657331405bd2b9016e1e345e180b70f1a1a3c11781a715d502de19584eb257202dc347876d05d3134429e85ba845f1db495640b78f1a19f40d38aed0b2e449c5ac83530b02175c3f287e726f2038431480b70fa61eec5db844f02862f6404e8659045e0cd438382e88b030c3c18a8bb70d0e2ea2275d2b9065616043c6937909d60a845de44eb89d60caa2c0c32b0f1a2fb4275c53b09d60cb4282878d26f218a4a7581430905157e2ab85b486574de4314878d1762050c0c4832b25722f3484e8533098f0c4c2af432ba5720ab2186c4eb065904662d086f70a82046217ac02515c20d5436c829f15b204ec372854b0b9d0b561bd832a804b2b642c0835505aa2b8c45c812f004a2b7c3b48ad315c20c543eb821915a24bec56d402586aa2b642c0853305aa2b8c45c802525f615445688ad5061a151c2638acd15a61e3417a458186aa0a7c16a8ae315b2009497d8ad102761be436e812f1e564bdc794402595b20d540978adb06aa009457044ad8dae162c43c435588f2))) (q (q (ReplayFast.packedGroup 6 0x28a42638a20807320945558a89095a2a8a012c025291a00242648004804b00242e293310342067c071809b007209e400485c5266206840cf80e3013600e41a680250ae6464c2d784d7074211e419186ca804b00242e293310342067c071809b00720d34012839f00c714dc00440258012171499881a1033e038c04d80c900f6050c329923325f60e843b481e3004a128c2d8806302ea05c405781a5164a2cbc9ae82f482eb19b406480230c8e06140ba8a4914960d8c93d41758b2208540528175042106165188a3314360d8493d41718cda02840d282f50a9e19e475d4063894608bc0c280630a9e0694059406394f217bc556402583c6050c004865325f617148ca80630a660ad401280b3034a2aac53c8aad098e2a8a059cb3716622c1c2638b38804b19b406480b3004605c401240b38cda032425380b302ee05b401286471e1a483c72942b58a6619b406480af030a070c25780258142069475986790049070e54f8a771532131c55040b38cda1a4c10680b2830b2a5c0d28b22816719b432d8dd90c8d02be011822f194e4b445c2409b8b2e212c9ad4039801206840cf807b1136194c919933125f6443c1a685c500720ad48c991950b721484031809b0481018e1e1947b0b86018a04dc76d0136010415b409b8eda0adc345920526e6026c902881b015e0e94363945123ba17cc88b80b302da3a2c7428e831d0230ec73f409b8eda1a3c01486b708fa061405981b703860a7c1d286c728a247742ee9117039a026c3d287a901fe17f43ef86f90dea1bbc25e8a830d72194432d41c38dca0e8c0e182b9835e204a15bc6b701750ad600481a1033e01ec267848909ae1384004819f0342122426b807b0072226c329923326620d342e286cb0a4a15f42d781d3048251ec15a920f29710ad616985df021f043c0b6816f1f6a3f5c1f38fc0821f043c77e8f1303f30f9c77a410f82f63b841f88ee680f700249a580cd0a4214948ca84890b5e45d201cd3310012194c120819f25f6443c01c8521232a133c0f840398012171488792fb0342067c919865326620d3412081f9113614142859193089616e4192876d053e4d5c15a82b7057200e431a88ae807300a4316810f0bba09f4064803900864c4c1ea807b08b205ac1f783f51e15116606484591ca21c6472b445987da399c707863708b239a203dc07b1c7e39147238e0908b2376a03dc16b00f63bfc77d8f0124ae3a0a1eac3d51e0a05ac72543d587aa0fd41f68e5887ab41b41f78e6c807302cc0e687a50f56456c3fb8039030b06141ea906d07c640921eac3ed07ce404a0c2d03f200e0fe48284039830a0f5401c87191dfd0616309818480730f5438c90371d5e400422b803887ab413c81e83f9200906161ea8065030a0fb438c8fa2830b3a4c7cf81851f2d142e0cf80090342133c24484d709c31db423c41f98012445c0fd81f90b7e0f0c05d82e30912135e2d591e2899b133c8c991c288f346242db43cf8dca13821d1c6e5027620ac8b98eea866f07c4120430ba5b231920f8c1f1104a0c6c18982e1834a2c0a0f8c1f1004606940d78b1c83e3153c0f881af05be0694590854716050b7e0d28ae483e307c414eca51034e28720f8c54f03e20a3654a854714e907c62a781f10a8e09560d38a2083e3069c51941ad9f663efc1f48e2082e312a425a822e815f0c6c18981ad14e9026e74b8e911d2a3a64750945f1d39018e0a8829c8013028c00984270012026c28280630e960e8c0d982f90dca0c94347932d0d023fcc05783e107ae3f143588fed0c82183c33d83ce815f156c0b88fda80c7002405180130ee6109c04d876f05f21b94285832505b205447b280630ab605c40ff40638d1e14141f083d70c7a416484a80630bc2182c0578faf03e23e2a0ffc76f05f24a0a051d2fb014607fc00482550efe1c5212ac1a510e903ae2a586dd06320dec37c8473256621c42ae850c814703ac48440a18142028c17a41ff81362234075c1a50013026c00480ea831b20bc3bf883a81d7026c46f8869031a241c075802303fe24144de888b0f0e443c2a6891283ff03ac04d88df031a241c43481a710d611142cc827f0dca04bc2a581ff0b9a431a075c09b11be06344838869034e21ac18a8255120a03ac489827f06ea261212ac09b11be06344838869062a0d742c787ef11161e1c887916512250636434801310d6026c46f812b25f62454146830b1d49026e0c6809b05460a7c19b801304aa1c5416f91a9221e033c8ac81a506f211e443a836106263c943c5887f0dda1f0c26686732371095604d8337198a004c26b818d05461604435891510d2235c0c083630e6e0c4c411887f110a221c3e187810f7a1984482933b122609fc1bc821510221f6c1708255235119863ec910f12250cde26b818d01360a8c27d81af25722454011886911ae0cdc2c5827e89af063404d944327ba135c37684fb035e109c434942503b906363f8818d04f2180216fc1a51211026e04d818d998a03bc16f833303be069c142883c8137026c009818d2352443c97d80cf0e2a1cac8ac86ad034a0a0c14f84790cc220f2395c27901351c560d289008d5b069444c418d8136443c97d8913031a21a2330cbf10031063648a801310d61fe41b1859304f2235c0c683558506008a0eec78b04fd063632b875d0e8d026e887842706aa) (ReplayFast.packedGroup 6 0x1b488c4141802206549ac941d047a00248bb41158c02086c9798017098a111411e8009032e4cfc24d40df90ea06ac13b40b58b4202d204cc099069902d600481b4803f242c00f8115031902560048670803f0454417801b012a008c485814111c20c3c0d3883d003e0ccc117817501be02d44238475117d05d600d814111c2069c41e809500460ccc475883b0a760454417830d1011050604a8480822b4de40118095834a06bc41e801311c1018e1c38213033e051c08a4011920e05044838011101a002413b85990aea23a447683ab061a105c47e88db06da018c1c382132782068404a819e802309dc2cc801111d2241c27d88ed082e236c1b680632176446421393c104de21140ba88fd248e025604a826482eb1b5c37d84a506f21e2c10f886e82e319f435584430d823902088c6f706b103f636e8b408163057c6fa40ad8b86180a04dc6d90dba331a031d10f0a1d011e11282c90bf900d601a845707f603f43fa40258c224832006c0090b8a009419c8047001a018c9dd849f09a2067405684cf0992128c2508387071e0e041c580b1057e227c2f5824107860444171816f0d16026a058c0090b8a009419c8047001a018c9dd849f09a2067405684cf0992128c1c3838f07020e2c29980b1022306144128023053a0a340d38a210bde28ca058c381048102b612880ad26b5018e0128387071e0e041c58339001203840cc865300c602c408891930932064c2bb85310482171444f83c32326064c29980e102ea06940d78b1702e22c541da815709523bca0bac6ed104a05d45498a2328de2a2a0bac1a7145212b45184111801214cc07084cf0b5616c40c98241030a20940888f37024f055c7774111821e0824075410f82d6057c76c40eb9bf2055c70340e396061be459040b180c600240128653033203841c3838f07020e2c19c84490a56133c2b881930482064c0f8406380120094329819901c2011c1c3838f07020ce401f804d008a094403184490a5e133c12085eb05c5018e00480250672011c0228251009a00fc329819901c20e1c1c78381016212642bb80630a6102ce33b8eb4816300240128339008e0114128804d007e194c0708387071e0e041c584cf048216c412880b1104a19941058668816314cc0c24047804a0d0405980b1008d02ce250844d115902c60128387071e0e041c58371068a00242e280e101d206640f6865309de022429585310a661dec37680b3081a165c27392f7064a206c24480e30162204c0d7917281c7038c0d78a6515322a845298a7706a242840e0886e81c7316c6328c2917ea03ac36e8565256502ce012819903da13bc298838f070e002429580e90ca617143bd80e101120e04031c0630b621db415b824080f72a2c0d38a2880c7227c26690f10cca0902012c025113600940d184a0808f038c09381ec80531e242cd8af4804b00a401280090b8a4bec99881a1033e194c03d8143008e464c2dc91950a6607e43b480b306da136437283251036018c08782b91f8a3eec35b86b11fca0ee47f6410f8dca070c8b98fc507c63eea031c6e500c645cc7e840b38a660e8a031c6e505723f42023d2fb221e0024012833f033e068424484d7099e050c03d865326621714023806301661db485e40b38012194c998824080c7004c1b28367027616f433681750192191c9838e8a808f4bec0318009004a0cfc0cf81a10912135c0a1807b0ca64cc42e2804700260d941b3813b0166010c1cd86f081670324267813b0dca02cc31f85f7041a0142023d2fb0016443c004819f0342133c03d86532662011c345920522820cda023c009004a0cfc0cf81a10912135c32985c5008e00240cf81a1099e0b7a023d4b91ef601340238e65021e3932031c009004a0cfc0cf81a10912135c0a1807b26624bec88794510222018c26781f9873a1db2088c6530b8a16fc1e184cf0ae2165c2d7852910f6186c19b836506ce02cc0ba81108167032409d809b08961164050854f098202ca0a7c01b02560aea04dc09b1de23bfc1fe8efc8137026c78983e51ded026e1f881f8804b026c012410f82de0fc46f9409b833e01ec0d04047808e412c2049052808f0fcc416402580120ad426784c909a2067c0a885c5221e0684071809b066e0024012834b056a0684244819f09ae226c2e284d101c6026c88784cf0992053c0a88143068e043c1ea80470d16010423e85bd0dca12f41838478897b135c1d085af0afa14942b6447d86460b32023c47d008e1b94a289117215d11f623e813b0646012a23ec47d0de105d60d2817515cd0f560a1820d07aa11f618383230b7a11e62768175153e2a5c2c7870682eb06945968175164603cc59743d58de204ec127804a821f002415a84cf0b8a00941a581a10912067c26b84d101c6026c44d84c9021e0834127820b0de20cf409d410f80120ad42e280250696067c0d0848909ae134444d910f099205441ea868b04f2043a22cc82b22e61a8a225c62b02de3ae475383e71d59043e021934d0ba217243878479073e043a1ead10f05c609e49a685c107850ad6012819f0896127c03d834b2326018c07682b526990e8e0a183a3015e06bc0b843a3834e06945498a951516131c53a42df80f61db215ac27d22d506160d781a505be2c7459084eb160505d629e88c682e32c5c5908b03098e2c7a057ca311466)) (q (ReplayFast.packedGroup 6 0x5460a880a283c3134c21f80a283a7129c05141c18146070486786b483870f649e48619017505a672781691c0106b6005800f106d000625c846d102e00041dd41a99dd605ac7154171835206d2061d3510bd2030a0a8c1ad25d638741f78fb0826f10f40b880a2817710e405d80a282330b8c05140b5876a028a029c151120e070c02987f904fe21a410c856e80a7070c08c831f016a04641b681c30526086c9f8924d071207440e98053026d074e0e9811880a704640e180b506da491c39d815100a6099411081e128860a2210dc869023209fc09481c302a2241c2c586d72656221440f90d5054619c20e1c1c304fd077628985650a21070e0a8890710d224541508094827b152c0ee411991be0544483827f025e0c5443484f501e7105c2b740cd8b421bdc2a092b2814703cc051811911ca04f463280cd0ec631841338240819b046405188e5027a319488c80cd0552046405188e50386176c62c41c38146046409e8c65265e42ec29080cd0ce6239488c80cf18c6070c2dc910d0c864cb45df8a870d2231820e1c119014604f46328507223106ae18c85410dee168426e41a386f60ad209ec0a3027a03cc120413d8146046462d80f30356028c08c8c630b260d8c09e8c5d26f2068c0c2c6d705ad04f69bc81a306f603bc3a581190146239407981ab04361394631830b18b63b3c43f90a90ea219cc31480e11e5a476428f800c8147028c07981ab034a33143aa40a3998a028c0c2813d046d061607981ab034a2a7c1b180a30ce234e40a186b31531028e07980a30702067c0a192fb034603cc0d581a5030a14cc29084db0386099c1318c99194e131c65442638702067c07981ab034a050c97d81850a66148426d82870385061607981ab034a0e040cf814325f6098c3b4909d030a1b340e14263a5f6068c07981ab04c6099c3c684d11932329c5e98585025a1b5c2a58379056a32a2131c0f3035606941c0819f028646a497d818508e2070a09ed13f0ece1452037c37f06d220cc6e18599098611147be93fd25ce04f43a4831d00dd03ce00980f2843f22ac36c887281e70464472815d023203cc10f859700263164630883918ca133c88791d9003a2efc2c780a9150e4b445b980e703461b0c5fa824b8fe2155a10fc119043d03ce08c80f3043f004c47240f38026046462c8c630232087c08c868f043603cc9688c6516e6090e3849118843f443c5df415d800a098208cc15d043e090c41c81188487087c1c882430482057429a81af14ca1b6454f411984860e441258671043e44640ae82410e1214d418d8187035e04645328a9f147a0e5c455424b8486087c88c815d072209043848535063622dc28292fb064a1b9427b8fc50512098c12589cf1f21090e95c821f843e069c0d5421f82ba0e4410f92ad01521db210fc243043e2a82130c4c304c1057615b93790346057495c87cc848705740d192fb0e960e4412186870b2e155c2da90bd0eda13940d78671153e2a6420b8a6484872064478821911ed05760ae86f9062206bc54f94191531057615c82430f1a069c0d5912702ba2f542a28b8682bb0d4437c831106ee1b640ae87a70aba11dc0b791f285731be4188881906ae1e2c47b42438df20c4413381a70356165c15c83330aae090c27285b48573449c86d8c090f16301215bc1af0ea90ad618986f908e64acc438855d27b50a3615a9095051a428a15ac2b50e321c9484542b5a12e1c6c83f428d8e3e4222130d18d0b2e098422284950955098622284c309c612aa11bc7cd046e06ac0d381a518ca2a841d38ca909a21da428042378f9a165c650821f00262a8463283a7062e13942af421f835e004c632421b98c2099c5434213943e028457c41f9846e4c420e0c67503823bcc2038ef6838310041fd8f0a837b0284598809f171506ae59681c103562c4c44b91a9037a2cbc3b3913f091e14020dec1c1164e06ac58981f915ee15041b291a9019e0e0469c80050b4206f40728ae7164a1b5c3df40e581ca098410985e8837b0d9444b830707421da413c81e3165606f417a41f983822c9c20b8b2483e34784a5141ed8dda136a0eec3130dae0ca439741c1912e06ac5898d39235207043698b2e83834bec0d18b2503562c4c69c8143090506ae1c8824103564de40d141aba5722cbc16c857f219a1be43c58b248347068c3c681ab185230fc85f8c3921f6162c4fc41ab998a068e53b81a31852004c0d28b04834706bc53b41978a962a2a0c6c54b154506162a58a9882a3004c05a4141873e376205ac601050602d2083c365020d02d643580b5025a09fa05ac869221e050419180b5223242ec0a0836510d6054448a82a3248e051c0da854103da0cf43678f77110a207c322827e82a302d4435814102a24d2c3768363062607720a8d119019e244c00f867302a224541bc818504f2235a0c2c7cb104505461b29157248d050643580b511be04ac18c88690b26437c36c8ea510fe47cc19a832f0f8642ec88c891502a2033c07681b51226150495a86ed269619cc12d40b584fe1fe405a801f028222448ef81e2828321ac8558ecf10d104562cb91410326481403391ae8137026c00d40bd817a241c48a8373061e0d5c1ca87e721564cac13f40bd8c020db408a81af11fa004413b8195261e04d409981410f2a05d44068009017a0eac1864175a176) (q (ReplayFast.packedGroup 6 0xe540ef863b03a60e5425185f50be2090412bc47b1555094e23d8a88848317c42fa84a308f618ec0e9839504824ab415a81a7166d090631c8342845708ac18683331c6d08ae80183791c890846959855d096d071e6f9832b1bd9070e0e381c306f20d9c71241c79f6638841d18fca838738741838fb6837702d480641b9882e300c5ae86b2835b0c5c7a2418f831e0c341998e3c831f39341bc900880bb017481e8e57062e40420c4d06906f2399a08bc3670746394a07ec0fd160104360868117066e0d1c72f41179c8a0c2c822410d9cce41e419e904c820b0784447813681c339d482b8317205903660698e5f1c6e0e8473340d381a64064185902081a70e8c1d39078813302642be40cf819e391472f830f1c6d033e0679019067a400a067c3a7062e4112065c37906b24062045c40b2041021e0fe94ab007638c202ec05d200a0ccc71c405d86f2094a003c285000d0066014813b10263baa003c019000e0a0413d81a716fa0064003805d045e02942c8910f05022f2463b80d9042a084202ed2b9050a0f9c140876d0675006695c800705020a1400c80cf0bb100661f3810d020a1bca003d2b90d1e0f9c998834508024de407182a101960dd414087030a66045c00c80070ce60174043831b0bae1fac3f487830f02061434d873103a60a9a043c3e70c5200640d6868f221e045c8d591e501c60a043819331068a10040708087031e3fdc1e585970c92070c346405d800e0f9c00c910f0d1e4de408b93a326620d14200827b05ce0902003c0cb05420b5413d80cb26f2001c00c862902862dac15f8b6880331a3c067400781960a84077831b06a6085433b873906ea175c3f287e721521f0c39a87bb0ea2477c00c82570c2a15a402e81b903ce1df43d887b30d7e472c0698007011606ec2c1822b038e193c373411787ce0a0434780e10eda0fc2065c3e709a21a3c95c80cb019f041415c40cb83124ae434783e726620d14200833906824de40708629019e0a0406581170412080498f82cd070a1c4440d8ea2831f1a3c1f39331068a10049bc80e10c52021c1e88117019709ec0d693510195062695c83e7021a1bcc14082ac81c713441f340cf87ce134495c828107ce1a3c381937905420a04590837d0cee09ec17a821507ce2c0c07193d5112622543c087c704b6033c0ce814303122c64189840283130a849ea889322020a043da8b1681af035c17a8659031d0366140827b031203642258b7c816302c40b581571c0902c60588ed68897195c230822e82572d040958449983604b45804443a0be40e4a538f50887f41fc1839066887b3dec77a44398872407c83383791cc910e621c901506b238f221cc267074e396a21ac31d06ca0a4ca3c828321e2109e0fb810a88373c540b68fd8881f25043cc810a84bb4de4300405787ce180402b827905e9015e140828300a609741cf89090012089402b89010626103a208cfb3062a3efa180c5cf02ae06aa02bc32100ae0c0413c800927ba2424207c01f05ea195c477854110ea155436b8fdb226e3f62180c909001223bc0b6827907c60c0443a40578506331402b805288170e84187904c8813152c0d1440782763c5a202ce5b062e41020efc1df00a5100e2998551030a1cc2110c0710441100688780e1033a130c90a8f7d128a47947fb43ff80a606bc3008011261d02462e8809126ad0ff60cf81430b9d0f462a883d087f739bc1d08e3c87f3399473783371c990ee671d830d1c950ed6809903f062e3962129ce49061a395a0dbc1b7066e0c3c81241b7a0fa0c5480e40db836e184401286410f621edc06d8f6a831b009430882530cfd044e1da8815077100e60c686f9007102de0d78052815302a40d78a3e8153233c05b822f01520fe205bc0b70636044c445841110f902de1c880b687f3069c17a4113971e10447928b8a821b0f9c2cb8113021a113a1fbd17b018a224409490ab1b860f8c79243f59cd641ac199904e87e704b418043f189a23cb484743ef8b9e29321f6c4c907ae10d21f5d247063e4d92180c3011e490fa62e8934c87cf0a140ef801e87cb074c0c2869c87c70d8c1b082f4842304b410843e1a35a0ed21ecc6d705690f562c786fe87a34a74264889c878f408c133907a87770f8431943b987c212fa1dac3e107a1028e20780a2874f0ffc05143a38802028a1d0c3fd01450e6e25480a2872f153c0514395896a028a1bcc3fb01450d9e1fc80a286b3101405143518a7e028a1a3c3f501450cf61f980a2866f0fc4051433387de028a195c3ed01450ca61f580a2862f0fa4051431587ce028a187c3e501450c361f180a2861710240514307880e028a174c4030145061631880a2818b14e406240478aa6011a000c3ed0001043e2c5818481d7043c07542e3802606ca16fc6a50b490b5e26184aa805b0fb401642cb88523dea164c36508f90afe1bb82ca803b004c00e402580ba009215dc41b08150ae61748008816f02dc0ef42b78d3e1c0215ac18915250aa629286c881730cfc05c42a18656077a143c15702da3cd213fc5f5078d099e1fb80a282d305a437142658a92028a131c25d00a501fe03f80a2818b031432286d70b160c9c40f90f2848319b415e8002846f46442294047808e2e42110c61d0427167c1ef41f983f2084a10dc31b151105f608f812302c505a60b4817d1145) (ReplayFast.packedGroup 6 0x7e2f885f508f617dc0ef81fd041618ec2ee801f1f66113c01d820d03ee021c7108f8d238e3cd40ac8ee3008a1e9485b80611fa644cc28e807123d602b2022c0071aba072c8aa8e99044a0114064941d05da031c2cb90cf089a4b9a00fc20d03be17d400d863b1cb610e420291c702ca3d4a00dc01b257217dc0ef805f003e16c431d820b0bea17cc05483cd0166083422c87a5216e11840fb81e6816702a41e6863b0bea077c105805f003e16c422740a98c76077c105805f003e16c400d80a9116e3efa054c63b03be001402f801f0b6216b4054822102ee05b471f8efb007e47b2054d1190035007e106801e80b34494a4e401f8c76082c00d805f003e1bc42d780050576446485d8199091e122408d8761001a1bf200fc01b00be17cc2f8820b03be17dc2fa86390c76177402c80a908f64ae4323801e81530834003863b0be617d40ef80f90bee177405482b907ba082c31c85f10036017c02c847b22e64d94a4a836b27620a541248795280e0682054c63b0bea077c10585bf01520ae4a4e81688153017c0548205215902a60ef85f50c76182410682b880b311ec3b38059072e402c8318fc9015208bc04d80b506d60fac63b8311188d02a60fe822526321eac3fb87a910b63f2483182ab0076417c05483bf0e3a1b5c832865f0eb2190483040a98caa02d463c8c1b06220dac1f58c4880b311ec3b380ef03fa01fc1cb905f2016393c02c944f1d61017e00d863b03be17d41a0805f041a22dc15c405f8152014c31c805f04f206ca02fc01b0c7202a4029863b03660e0c1a085f50be617042df820d04e20e7415d800922320df4247934d05f2017c3b040a98c72331409f401f9f9a41c4394905e803707342f881df0036007c2df863b04163f342fa900f041a394c18b83a702ca110a00fc5b1003e006c2fa85f10c760834067848d2351007e31c876c803717c42fa863b0c72007c98e81df05ce11ec2d6801b000a1db413c82bd0166073c0548dc3008a0a020e7c6390be218ec0ef801f05ce17d498e847b00360af405980a9000e0322059c5f10c7618e40ef801f05ce17d498e847b057a1db400d8007041a078c13886470cee0b7c07d8e5481531db413881e305be02ca00fc1cd039e130c054820b0bee17cc31c829105a60c6400f42918c721db40e681cf05220114152876d0986134413c80d78c8e069406b42918c721db40e681cf0b5e18ec0028280850b46a40cc87a285030e643d141cf8bee077c0fe80a90be618ec2fa801b039a17c423d863904160e5c83182ab20161db400281cf0e3a419444f844704534d9425841cf8cae19540e741cd8c721daa0c6c1a500ad02a631c876b0416077c2fa863b0152083404340a98c721db413c86390986134432381a50026035a02cc45b045202a200fc76d04f207ca00dc20b03be17dc2fa85f10be618e431d801f00b2073400d876d06ca0b3c149889f05020a14268818d00450a167e88fc90e363f4a140c76d003e16c423d8fb304f20a4411741cd8c72007c31d80050416077c2fa81cd0b6216b4106845304420a020e6c29f0c72007c10581df0bee17cc0e6802309a24b0c0fe8fd1027622920e6c63b0416077c2fa818d841a021c0c6807f1c39063603f8e23061e387c246848b1bc238a432081f7031a3852043cfb31f920e9c71040598c72077c2fb85f50be618ec003820d0046021c02c40f9850a4042043c01f010e01fc07c82ab02f6398207cce110e523832043c0050b6216b40fe82ab00ba395c11080f51d95016631c8007004607dc106801f0c76001410581df0bee17d42f985dd00361db413c8271086a0b7c44f845d0b6216b40fe808700b2073411091c70f4a03e415690b700c247fc700445d80360b4c00f894505f608bc011801f054a028422e8291816a0a4222ecea90e463a9a227cfb31f7e083422742ad9f1a3e8c38e8fa480b317dc0ef820b0bea17cc31d80590f624484106845880b3082c0ef85f50c7608340f3805908a5079e1568e1880b30ae42308e3f207601648ff861103ce0ed491e82d908ba3d12230c2b900ca210c86287fb05b20ed49aa85211c020c5c79d445d8a424d52202c405202911660fe808700ba49b4229cfb31f7e113e18b8e208897112c0bb8fbc8807100c73d444b862e05dc7e343d19f3a0c5c70d437d87a20df2201d031062e4162200ce2d1cee39ec71e8e13004a00ec6c143f187e20cf41d3900887e339341878e3c87a30f4471c830f1c910f9e18b904a87a30cf41d3900486fb406c82383171cc10a068d48280868712340ce43418c76156a19cc06511510b9e004855885730ae48058e31067a3ff215cc2b9074e0c5c81a42b99c7e0c3c727425784ae403a156cf95062e3e6a153c8030aad0a868e3819c850b395c1d39062850344643b6427b8b5e229a12bd039062e394a129cf5102be394a120c3970db211720efc6390c76077c120822f0736001c01142418bea18e40ef801f0be2128c23d41df800e077a054c0a916e9077e0ef863b03a60e542fa85f10c5e09041298013144e095c3388aa304b70d8c1f9425780a62a8c13286d71d9e22143c0872d0dda136c55686f925f629e2129c1d3072a014c25182531546099436b932b110a1e0410d8732848318ec1ca8053094617d42f8847a83bf18ec0e98395094617d42f881df04ae014a0efccc50c76))))) (q (q (q (ReplayFast.packedGroup 6 0x15ec0c981de83cf0c8c3b641938326079c00280090b6210c409d8d0302d634820f3c0090b6200142a88431085e0d14681817702d6067c9198d6d1a4244a4162881d05ee375a0cac4cf0011064e2ba8193032a00242d88345000a10c4681815f1a62119c0d041df8b6e4a7413d41d3a3ce00220b9c74d02e64f0c703417382e6059c76c41cf8b7200220e6c6f30011066679d8f45062a3d3a0c6c01f033200e208cc43b023103be368800880a7006c31f40098012001c0294057861a37fa004c18d0026015c077800880af0694171805681bb381c0b08e2c812f04bc204408f812e023c88440ab8b2a111406e888306de02aa0d9c59502ba220c16b419b833631dc13781b283372a2c1cb910f030a0e5413b8bc30396039c616819b18f619dc3e041b384ee20e40d98c7a8397069458b41b395162f0c13b81a5162e165c0d980e7214a30b463c8c670b1e1b0c8ec824b17f106ce545827716ee31e400292d104c2319a0cdc277030a069458b853522322fe463c87090cba2dda0ccc1d3003e008a0c5d06b20220e848314165803605920c3c30b074e409a0b4c3fb1cc9059609983030c7d04fe1ac832904ce38ba099c01b21e104961418279004600e435388890f0a195408e83630b22061c02980c7019219b40528ec103161d9c184411d86aa03e61b18039258a21fc85480f9023a4bec01c859106c64b14442881f10fe42a409292a30aca4f5453d86d70a9604b427f4125824a0dec9ca4125a21e293a08ec835036903e607c86771a72443c0a18a4f116a231409e8a5681f319dc97d80f8821f0c6412040f9836a000c69c910f02860fba06fc48f091a003201cc0df14f24bec0da80390335037e01c810f14cd00e6029803915122aac0098a2706c6000c53c831301be2ab426d86ed0f162a8a06fc0391512000c53c8aab1a72050c2418aa280732aac08e86710072299c06f8aad01f229e41c383fc823b00e453392fb021e29e201cc0df155a0e4402981a7144e1a1c01c8a78821f2aac07cc77f1545037e0d38053144e20e485d8535004644644258a67147e037c1c8805306ea29541c6821b0046014ca608aab066222ac13a859d144d037ea2b8aaa81b705dc0b681611c9a3c1c3458f4a80230c6436c854100a60044544858f0fde22143c084a501b61cba008c3190db2037c54a80cd0022173a06fd2ab00a5036e09286ed14ea2a543b1933c818f02f451d80b3036a031c52581a705ea014c29a92fb0e9d031e05e8a3b063602cc0da92fb14721be4520854b095a292205eca49016606d4520805300264bec69c83e31472050c18984830f1607b452540b3816628ec52080bd1496014c52483f7064e1aea05ec05305160bd452483e307e502de00d8688816702dc0598a3714925094029853505ea0fcc52040b79492292c10c8a408167292420b8a40814f189c5104099955628c40528a48812b0fe47328f7b07e1017e7f48fbd062a3f1a00ac06507c100461b8939a801300240088053035e236a008c0b70022002402f92fb075615540ff4011816e017c13b880d11fa0a6c04a400980220974029801100ae17541b1805f0b46037c3428009021e19c2008c0b711d202f41ff813306da00440ca838703d64bec00a808f22ee067a03bc0b527d1017e03b92fb25724f74029805f035e23a202fd2b900be4f740298671035e09dc20b88da80ef4f7495c805f0012246c19285550f8a0be492f405fa7ba014c300836d035e017a017c01b237d009600983651b8a009414a811d059900961b2917d059a0b4c14b945a8007000c6e28293063a0d94a318106800700940298003005e083427e402f80a6000c1f68025800609a4141843504f219b43238025081e07d406c851f0a3a0082001c00305a20c741b2924d05260dfc9b881ef0531009601280528007014c134828305260c741b28003086a01cc0178279004b19b43238024805f3da4a514025804a16c4017407380ee103a001c053002609a4059876705060a4c1bf831d06ca000c03985ad0b5e0d344508099018e080c114409986fe0c740f0803f03ea504a039c27906ca004c18e837f05260a0c02982690ece02cc0018073009608a40f78285278901ce149836506fe0d341348767063a489c06380730b8202b4010825f014e026411140c783ee480c085407385260dfc134831d220e008417f80a700e607d42b3927322ed000e338873d069600ac16780c70cda191c68680470dee000c05686e0818f09242fc821c816709e406440a98906055c204408b8456095a043c5970461017e0098011032a004c88c90bb00222002022c1a5035e2c52017c02f008a41341869068808b0d9c18a9038805f4084801832b201d0096012840b01160cdc8014025a03241e418a9044803f0e541cd822e8037011400f801b041617dc2fa85f30c7608340fb805f1c7a40c47cc8f75005e49b43d290b722b647fc8198087201212342458799004a40ba043c5bf0b8643148f8833880bf17cc2fb85f500be0f44201844b1c26393401d926d00ca1e9485b915b0ff6431419c8e7d05b214149aa405f8be617dc2fa848d091605dc6f284011c3500963088025247a3b12022c63b003e006c10585f70bea17c42f985dd1ff23db47de8ff1007608340fb8e2d1f260c5c7e3848d09163b2406d8ff4803f077c00d85f10c7241d400f800704c5) (ReplayFast.packedGroup 6 0x3d62194cf7b0407080c8344253816238dc73380d38bea0f0c2fa922d03d902c60698e370162397c1748e5304a639c4179c24b0261058e12587990ef6058a129c0b10e4a397a058c2530a3e02c4129851719f20e62129ccf905ba223a069c30701a60ca412982f3111d0aae242818284a70c1c28f80b10556094a058c77b01610ca606983070616417c125877b03d63c52182c51707310bce1558d9905bb07b41cc80492422170c2df87a109e50aae11582d081a718bc0698307201e08ac81641fd843a442c2428ff70305076e7a0815f1c6d0726021909880670f3410681f50402082476e8f0b1dbe3b9c19481b70c2e3c4c8eb804322a63c748f68ed50bda0aac91e87b1224249b40e48033044a3a24171944e838f0cdc18a832b1de63c248eb82091e1e1c9c77141b7836e0cac1b38ef0836f3bfc1868ef682d7071c6f740ab82d602ac0db81db06ce0cac80341b7872e02ac0db816b045640cc18a905a836f06dc82440ab83fa02ac3ea41fd82d60e5c1f582dd03fa392c183903e85bb08ac82d822b068e39f20b5c39720fa414416e8e6d062e0ccc812906d043a057c0b58f5b1e3e1d5c026811b0976430216ed05105ba3d6c0b082091fcd0b7616e906d061a4094021800722a50b761cb907d0456425a11cd03320b60c5c73e41c3876a0ee41bc8333200d07061a3832b1bdd064e82983071c99062e30e8052830f1864029416982d2061c83f83a3203d0206040905320120e8c726408181020c541a38e3c830709ec2be8241067e064a040ce6f062e409a03cc3f1203e0f9c73240599e860c347a9405180f222c418386e88017001c0c5805910c2002c0c5805922a60b748bf822b00a1002e003830505ba062c02c822b00160bcc4308051878e02ea005c30500160b740c58059044608ac1f6808100a24c4c05d81c30a3e05b40e0408188fe19b2028c36300a2002c0078dc50176529c28f933f0102060c1c3823880a34c4c0284363848a0322182c2dd078e0b740c58059060a21eca534305807e210416e80590456001c104818d060a10440b683f2860b3c2c0b68fca85bb1a8416e800d06090d5659085cf15e90c162ab805885bb0164430818a80230ad40088a62850f0fcc785421386563cfa0c5c6b1031507960ce83db00e1062e9898629033a062c02c822b03ca019c907820d031a082414341e580b208ac0c58edb03ca02ea0edd03f20da0c54809418b80b2062c1ed8556831701641118005033a01c6038821280b3076c69c82dd03b6098443d8005031608a402c418b85ba1e640ed8261060a063443d8053262647ec0c54305998a076a16ec1db04c24c4c43d8053011e0ff48d441db8d620f1c35882dd03b6123445b835483b71ac48fd82dd03b6063498983f706de0d8c0f0818b060a149c24e852d06a90fde16e8005045212140ce827b00ea048c1fb42dd8d624c4c0ed808f0452046400282dd0afa121c244800d033a0fec7bc43fd8452001424482dd0af90bde022803883b70ff435081db05ed0ff607192b906a90fae731907d068e412216ec66d10f60b72187c30f07d50fee007801701110b7613c822907f6123c006857705860b743b643fb8aee1284887911923650fde246912521ed0b6e7a38f3d062a3d5214ec29d034a06bc572428785b60a1c1f9cefb062a3bca0c5c18b072e419438c905c87db1abc1e3c87b00a50ae613090f0811f0f1c047413f857204fc15c83ed1c660c3472043ef8fa20dfc85343ed85720ccc1bc8ffe87bb3ea47d3871d1f1d0c3e1ee8fd7061e3eda1eec3cd062a0f721f5cfc31f620e847e043e18c3a0f460ca8052878f0f4417483c687a30f44194826720010f461e8900c87bf3bf477a83151e250f767da83371f610f461879036878f023c19b83a11ff90efe1318248846f17d411b43af840a43821d6c0530266230a0c5c18b078e0ba41b3901a811f023c8058fff0656405a047c08f206a0c5482e408f861a0d9c8214009811e00220d9c1b30011090e1218008875711ec004427b84f60022043c0870011039e073800880df01bc004415d82ba00221cec3ad00110e6e918800887333df40044115822a00221c6c687001108de11b800886fb181c004436f8c4a00221b1c60500110d563818008869b14d4004434b8b0e00221a2c56300110d062b380088677140400443398b0a0022198c5e500110c2644180088607137c00442ff8b4e002217cc4d900110a2e145800885ef476400442f5875e0022176c85300110b9e2e2800885c7171c00442df8db6002216bc8e300110b4e26d800885a3176c00442cd86760022162d0bd00110abe157800885774a7400442ad9b860022152d4c300110a6e958800885334884004425184a2002214bc2a500110a569558008852345040044285a31a0022140d1c1001109de89f800884eb446c004426f8aa20022131c763001109863b4800884bf1d9c004425d89aa002212bc4c90011092e2618008849316ec00442418b6e0022118c5b5001108be2d98008845716c400442298b5e0022111c5ad001108762d580088437165c00442058b2a0022101c35920f107fe4a28008820700242ca91110206171a055c009098616540ff92150b8e188c027806b07be1ebc05590d283ff002402191ed020615820fec32b068e39620f6d321001107ae0b7816b1cbd077e00485790aea)) (q (ReplayFast.packedGroup 6 0xec9a74059806a39bc02980590d3e06da02cc0351cde014c3548015006a39bc0c88e5b00a601447268f7b1c7a022c22a8007050606dc002807104360bda028c3cd1ef6063a026c61f0c3a186c70d8e4d033200f61728509006d00d60af800080631dec028402d8aae03840028304802b005421c802d006200d483783591cdd00d618582e91cb500c621c802d087e3992016c22f040a3dea00ac01502d200c483f802d1cca0d1c0b1904a80630054018803507f20c2c19e9052806b058c0b44031802a05a4016c2f30519005600a83cd00f21eb40b94015800200541f081671c9900560ca818b209500060008f53049600047a98257002a3d740188f57006a3d2c18a8347005900d60008f53043a34c415580a7100607ac03585ca806300547ae83a1061600b67a187d51c0d005610680011ea60654703825703163d2c075831704fe3d0a000c2d1026e000400a8e07060e0de47ae8f7b1e85005600084a3002a07247a1820d02f100562518f4b00b20cac8688f5c8003128c137804d1e8600c421984211eba3d2c00a800108aa115c7b08e8f007a001c1228109012500567a5860b0d1e1a5c34a8f611ec6080400381f51e5e3ccc0168015036a0b6437d8f670c420b0c3894031809a3d0c7038031083e3d7401a868f0d2e1a547b08f63000e125c76280f70072115c74782450cd900d62f18e07006a3a3c04480ea8063381c02684a31e9602ec018805b03ee3ccc30b8101022500c63478007031a038c7b08137009a107c2198f431e96381c22a85e7006200e407881f71e6504de251824881c7001c0c684a301c608bc2b982b70cda1264122823f03ee10542118e8f1e5e3ccc7a187f31c0d038e2f88007031a128c026841f086607dc7a18edb1c0e09343358245047e3a3c0ea8f2e809b10ac2148f5d08263d2c2128f531c0e0404075804d05a237141e58f2f0bf6215c34b8f60814f381c12b830b1eae03ac20c80d907463d0a044c08905a2073c10d800702710226703825706160e8c7ab80d91e85015608a80550026045411580890ed9023e28f81e481130e3c05b82c721760d3405d8159029244b202ac1cd00aa001410d8803001a061c0404075840a01a65108125150500a6220858c802f04642468169033a0464242827b02fa148c03a85ca801f155c04780e30ce2005c08c808f01c60d441ef815705b601a4044800f274a0d441ef811902ae0b6c03492050522029c187831f064200a200bc08f0232038c01f8016814f05ec0b683de81430284053408f8aae023a033c137079a06540338557041a023a033c1370faa04dc00383cd032a1bac03391ed0207010c0814137879a04dc0d683cd032a0a942ab813e854b3dec09bc3cd032a155c09b42a1815a0a56131833a850f04a41a54267873e0922129c39f039d08de1cf8240844304dc13780d28427004c58081a5198a29c2101c0fd034a33148b9413f886e04fa0fec48f067107b606f91a883af507c90740ff87ae095c07f40fd81fa1b640eb4191840a073a0c4c6d906ba0c0202ac21b01c603640c481d308fe064402a91ae822b045401f868b013f47b40ce4099813207b4050809f166d07b604c80a1171d005e8f68089033a005c7bc41df867e077a0f5c4ef0aad02b61a281eb04de510ca0780ad03da09f414a866e83db18f413186bc83d7132c1df4019903600620edc58f0b122ad207dc0fb1d6e377a02ec05d23de0fd40e0c1c1068e0cac72b41c19c920c1c81e40ff826e10dc0268236815b02b41a2935481f703fc07d8e58836f0df424e41ad85a200bc1734199a0b641dc1998e7c82d7086c13081ce822f05ac0ab8116805300a40d7882a81b7036c7e341038206481413a41799ea60d9c7ae416b833205e40b58f388327323c0d78aca831301240268290830747b4171405780ae3cec0d68e0080af015c19983791e71016602c8f4a82f30d9c1868f488257112414f812f025505ae109819881a7034c0b58fbf060e3f0a0b5c34706663f2a0acc21b000a0be40ac8290826305ac0988eff06663c2a0acc04908d248442e1886c826305ac0e083071df504b655a812d1461047e2e99118822f06dc143405780ae37f2086c6f714650386086819301c20ccc737410da0de41041a38e5a81c30cac0c940d39c42387c1958e2481371b9404d8df6819f019433140b1835205b46fb408b819e038405880d30115038606780b101c23914729832b1ccd0386070830706664132070d069068e40e2067c0b1022e033c086822b21220d1c82b40d9843a1dec237846501b2060a067c11f0162033c11580e0823f17d408f811708d607ac0bc8f14823f092c16541178162045c08f820b0219047e0588117021a033c125827f0de1045e1158e7481b3013408f90c122f102c605881310766036408b81fd0685045e09880b1022e0622098c61d07a202c40ac813103b6394c1338e5f044639d20edc0b102b204c41d3837920be088c83a415999f20de46cc41318462088415040cb840a092c94740b18162094c09880cb049607b41d5804902b247bc101415984960eac22282050f260b72065c0b1019604c66d88d7b0bea0ac2065c0b1019612140ac8131111e0a947bd907902c61c5c846415981960654058818b2041032e0ac8253201e032c0589021238e076a0acc88f04a602c41ed8329294e1dec7bd8f1b02b2) (q (ReplayFast.packedGroup 6 0xe643c98519035a1be4055406b80ce00141a8807d0659019e003820504ba0b5c0da93f71515019608c822b01750066192801880c30c841f7405d80220cc202bc01105d9006e00d82b8809b09741e4403f84be220201dc1df055d00761c580e4802b001c035920480230a0c003804d007e19c400a803b032a004400e8057186e30b40c480c5050e2fba02bc0e7071a0ec40a181b918f606245fc4011800e00ec008801505c20ec40a1804d007e19c40d28b1f16420d5458b80c50d6604a413983e2809b0054008803b032a0134124823104c2086c97d82e0809b4bec0ca804d0dca09bc29980150076015c0b58c3517de30b4409881b064a04bc281858b1fa20d9c0874057802a004401d8056809b0054008803b25f6013402bc28305c1013600392fb032a09bc00280150076086c0b5836d0696073c61a8c2d026a1b5c047811500ba47dc35b80ba8087074c0688250802b06bc008c007007606540218011002a209453a804d1442086c11882990a662a1453d821926561b5c338888504de1e040028733011e045431781c10176034c37282c123ed0136003803b002200540d38a74802b001c01d8011032a09840e7821b00e90046003804325f619c401f8011002a0e341368a72802b001c97d8671007e00441418a9506360e1c0cf814300290046003828325f60e1c0cf81430ce2010c0268011071a288c3418a8a809b001c14192fb070e067c0a1867100ae0afc0264057800e0ddc97d8671071a45cc1db4043800e00ec0ca8a8305060ad40218a3104360a64565838d25f629c433881b11569010e14181a7056900ee1418065035e001c0328311032a00ec3388541028a1bec01f8043046201842ab40438436005201fc195054100ee0ca8071000e019401f8acb156a1be40d38a31007645cc04b8a70807f019418882d9008601442a584ad034e00fa021c00700ca065416c821b046214cc0338ab7008602048b9803b86da0d2c2068135000e086c1818115032a08c4002808f02ba08f400680570075020618888790aba3652033c007032a086c1818005046214cc032831105b212b436b877f26561be4539888506961e040478115026a1ccc02e862f109a034a032c00705b2019441282b5032e2a2c36b8067152a1be40d1878b256a04a41a781d31445019e0ca806700e3098c123824880cf001c03281950ce215040a286fb00e2019c0ee91011126370414a8a9480e30194056807080cb020c032407d89d20e62032c00706261a3c0448081012619c42a08145013e31ec63c899100a2118c1bd85a10b9e224c44a92b317f2462c19688dd05d61e7488086d506da0d2c19a828f0ad618340ee825102520eec032809d02fe214407a807d011a1a6204fc007012619c40a285410112069418982d900ce01fc0ee88312202209c3cf889310de05fc0948dc10b52323c1a58c030db21292049c08901020c4c0ca8c7b18f2014410d8285060614cc0498813069604d44058bc3013e2ddc96881b318cd027e003819a8127001c1bd821103362dda044c6f905b20e146478c7b0dae0c4c3bf8c03000e06540448005034a2c8410d834b022a0a14047813500ba4754426815081130b5c10d81a51641020e0ca8263015a0924123833a810306540d28081003a2c7a040c6d701521b5c2c5854b062612dc13e8b8080f304f4193878a80e3001c54a8a8b09060ad2030c007028a02b41b981af00c204f415f819280c3001c0568313028a0dcc16c868f156e2ad411680cd11ba0bac44986d50c1a44041dd81dd019e213a02bc143032a18f48e391ef0aae015c29081c280bf0a7c09d86e500be04ac03881a5166e03f40308b5280e3017c0d28b4080bf06940388b31053e03f41ae8b3f27da22143c086550b1e0c643728079161247cc0b784730e5e017c5a14079864209e43368fec80e3001c07986df025e0a7c372813b034a1dfc58388c700c3152c2578f171e5208ac787405f8dda0b4a02dc007014101662ab81fe80ab098412f91aa80a3001c03d81af03950136003807a8087001c53d86f9156d00fe00383bc807b001c54a8a510a862a2a00ac007034e043400a8a28807709bc2488821017500d610d90c0806702140418026806309bc02a402d8e7a13c41cc4015857e1ff45ab4001802a082401980310c5200b400a8001006a00fc20e816100bd00d601a8000806700540008033041e00d60b0812680670054314803f013d00c63148015005a00040ab81610066083c01a806b241e00c201ac117039e086c0eb40339dde3ef47ea920f061a01ac06d40319df23c441b38f20805b005401682cd0fa900b600a8209002a010c027802d000200c421691d5006a00ec019815b1fd100ee00a80010656071c0ad8fd4806b3f1c82c872720a500c63bd80150086013c0c1402d802a010c12583c4802b00540168031006a00b40ca8001009a00ec0c581330c3e08e40af8e4d007a386a026c015005a0874002862f009900d600a802d043a06540028053006a013615380808077057c7374035805a0054018c0d901d500b600a80350c5e03840188e5b06ce38f4016877b01d500b6317802c806318bc00283a3060e405401883050aad00d600080351cde013400a8557006a39bc0c88e5b002a01447268f7b1c7a0014000851d1cfa0164038821b01ba03ac0fd82070276386c709829f00c2) (ReplayFast.packedGroup 6 0x1d2c0f38007004200a401682c50036000c03483130062152c1918fde806300440038029005a0b1401a802100e2008a016c007004200a4000800b00060dfc13781b5007600d437291730dee428c00d829706d24a8402182f10466524a00dc007079d002e003800104de06d42998021005200d43a58d390026050c03480af27ee047455a40018022001c0108029006a008c02d8011000e008c00081b5030a155c010802906a200d401c93f7016a0184034800300fa20ac09d843c80030044003802d0a0a00840c68029006a00e401181850002002c115806100ce00c400d80531ef6187c01b80b500e32ad407c8a28806f00d48098ffd1f2a1be401b40318022001c010818d0072008c83486550c8e2ad401881ba80cf00b4014851f1a7101860098028800300b401480010a3e14840098011000e008c0c280350052008403380531ef6187c030806906261be47fd820f0471019e00380350052008484b807d0df201760018068805b001c0088023005a09041cb8571075a061483f402d8022001c01a80290042008c016805b956a03e4026c013145100b600380110042002c2828029006a00e40118265016a00b432381850062405c00d80530316093c80e861f1ffe1be4105803707b900c601082f91ef617fc03e402d800e008401c80b504ca022c3ea90188053004400380291516016c0168671004200d43a580390046065c15a86550dae1d044428887103e203c018804c80b7001c014802100721624545402d800e00a401a874b15164fdc0168a74806b001c02d80351596008400981251465016e01a82790022001c010803505a6016c38581b50a821bb4145825f004602f4323866d0192017410f8ec1000607e202ec00700220084064866d0c8e0264760405b800e004401a82d30dda0a2c1c1825f004200e4011805d017a191c33680c905ea016c5188a5f150602640c0835f0fb2085468587b90f2e1f84109405b800e0084064803925223b04442805b014a1e0418988111451017613c8034807b001c0964035800e00a454a8007005200f402e8a8b0a7200d202ec00700520994545403d8022001c01482b50046008401c803d14461a9c443880f110a207c02e8a8b00520f64026405d800e00a417f81b504b62a2a01ec011000e008401c8029056a163c0118655043600f454583d90e822214443881f101e013418481b5289643541438a62809b004400380210072163c0118655031a01da01ec53305760e5a013c02700ba155a014c011000e008401c8023009a00f401489bd00ce221419783770f9e2adc54281a7056628cc1c68a72807b004400380210636008c1c88039005219541ab89bd00ce2214443837106ea207c3c183e5000e00d400380210072076c0038021007a1e2c13586ed23fa0a7452681a104360db41219358807b001c01e406b8022090c3b682c480cf001c00880210636008c1ea8038809b001c008802106e60c6c011803907aa00a201ed10f14ad00d617f86708063095c02b4029800e00a40038031018e090c07780e70022001c0118acb14be0b5454140318022001c010831b072200e4011822506a6196401880870cda00d41a691190dca45cc7f6864b26f64d9c19240358022001c10d839115961db43f68241004e19c2018c0070053069c5184021804207fa013c007002200c2010c00700420e440d9807b002211140108391040a009c002855723c642ec3b68000804f001c0d9826f036a00840138143028a0ec412a4027800e06cc13781b5088a00841028027034e0afc519873b071e0f4c10b4027800e443c0d98021078209d4065809d017e193405980070636069c2c18a1c8043001c0338021004e00a40da802d870e0ec40d0814301da00f2014d2fb00cd009e013839d0022001c0338021004e0ad401181851516162c08782a314c5009e0ff800700ce008415a8027036a1cec545825b082e288c531836d05260c7c1cc80d526e1009e0038067004206d41c48705056a11148fe802d1516155c12d84171446298c852804d006a0db4048402180f207fc013825d040a094c0038021036a01ac13c800706fe081406380290d9e45cc1b2829304e20e4c167802b03de15f417e82a9021500a600386f70b4201c455a83b10026050c0148a3080e3004400380230cae0d843a1887f21524e740f1406f82ee02c2013c55700430044003802303fe09bc002818500e208ac013806f002209bc1908165064209bc03e8365052600844a081f10a3a07d405d407d800e20ac03e4027845609bc0a581530a3e148428d8749075e009c0038279010220ac0d6807c81030044190837f06ca0a4c0f4804b03e20e4c89b839a80fb001c8b986e502763c72038c007002209bc13480010296054c2908749027620ac79080530c3e0182035d2fb000e2b2c00381b5156e096c51982ad214a04a417780c680cf001c033807100f2004c5658a3300d606d412d8ab680d701ac69c407984be0b42038c00700e2019c54a838f0e7608141134075862601e2038c39d0022001c4128023030a0e5c1258a8b07b20ad42c583a9029a288c32b80c1147501ae1ce8005040a11148f181fe80cf019c0038d39235201b400983810e960814222824b03fe01ac1a4802b000a0b5c38881712252347c164882a80d7478c4604067800e29d40338005040a01ac338844503fe)))) (q (q (ReplayFast.packedGroup 5 0x10469c803100060e0413887e106460b24083820d074a1b1c2f481ed28060154006851f2255001e00091a9002606fc1c092331a7202148a3801b06ca09e41918201004a4e44926815504de001c0e2841b0a9600f200dc0012352004c0df801984f200043728013004a00a402182031d79001e0008013000d000e0008d392352004c12f82d3000614842ab8281040a06fc008800b84f200fc12f801300f2009401480431d81000e000827703fa46a2000c001221e002a000c02100020814013801b006a019c00c836b00b209740e78003005a018a00dc02700462c5c58f86d70b16152c00d8001073a4bec027805b030a2c0c189814d0e66193443b880701460ecc06540018046009c000802100a2011497d801b163e152c2c5865516061b5c189814d00ae0612033c023162e2c7c58186fb028a01d2000c0350002019c36786e504e6009c094802300420144022801b163e162c32a866680cf0ec4013806706d60c7c025406986d600ac0ec806280970a4c025845080cf009c00cc0230042014457a8417163d00060338027000242ec2f4914702ea055400c86e5041212ca00cc01906d6074442f401980420062033c027000242ec2f4838f00d2019c2ab8105078a005a034c027000242ec0ba81550242048c2f49147071e095c11d80690dca51848c384b3265e047c3c7822322e901a6011922901fa0c9440d81a8804f086c0358243004d000601a80230042014400093f71641017e03b80690019015e12b82ff00ad00b605f83c104e9005602f802d0029017e17180e902060172001c73b0005005600a827480030b8400040118022017c000407b81f6000203bc011031501c6008809a80d300440c340538022014a003c0070022035a00fc011003e0002022c0450001019e00880b680c3001c0614047800e011a02ec00723d9016e1ca8000809f01fc000404d82820002021c00703f100f60de8000807700440a7403980220af201bc007287900d600386708063001c345402d800e013a014c01103e50096008866c804706940004021835e000200dc0111639002e00880070511000e008876c80030044003803500520084011800301f200042a5804c8007001c000854b1569000600880070052000401080350072008c0ed800b0caa03e40308a290dae1d04442878108e601a400186e510560094062826f0369002e0148013000e00a455a8021006a00f4005801b0d9e1b94204805c8017001c0148a31004200f4000803504de002c0da800322e6084c1ad81aa803700f400d8025800e45cc203401b800e00a455a8021000601a4189801b004a13e409c8e9b04f2026200dc011006a) (ReplayFast.packedGroup 4 0x469c800f0a3e001402780031cde05b4115822300ca0134024870c801b000469c800f0a3e013c8d48003030a016c06f800d1ca200bc72d400f83fe000400180070de2099c00780012352000c12b848d0452013c04a400f800e000c00082370de1002600486e5000e000c007801500de000400382ad002500563728001000e0ab400181a90027008c07e400f86420002004c00125f634e48d4800706ca0c740838293017212c400e806907d24dc2003c001002604ec0008d3905f6004c3ab827504f2000400380251a72046c8d4806d001e055418e803506ca002417d801304be000c3ab804b28a2095c911807b084e1bdc1a081e1008e00e424982231a1a1b12007c009000609bc07f4009800234e408d91a900da004c003800300121d5c007805f00ca147c00b81e0801f00040aa8073086a003a003c007001304ec0098000800f09640004003800e00040098011002a001c0018001070248cc69c801300360e74004815502460e6414f8018803700040098011000f001c00a8007001208140018001070248cc69c801305be0a041ce825d084210ac89493a502460e6417380cb067e00ac11a885f00331b9438880010046080c22f8dd28013000469c91a9028e005416f803308560022003c0012352004c0df8007003e006400091a900ba)) (q (ReplayFast.packedGroup 2 0x36000800f000a09bc01a8009000e0ab4001829b0e2201ec22f81110df61bdc12d8c4a800b003c2ab804f000234e400780070006147c00680051bf201c411580130261001600680011a72003c28f85210702001c15680030076004c05580050e421f84191822b0441004e000800700a60c8ca2893b8800b) (q (ReplayFast.packedGroup 1 0x400382ad001a0814008800b0005005612b8004802709e40304003801e001413780090e2200041c092331a72055400382ad000600dc03d802308bd) (ReplayFast.packedGroup 0 0x90002001c156800f1a7200141378013002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31099 : (runProg 6 (evenMask 217) (s31099,get4 s31099 0) p31099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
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
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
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
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 53] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h60 h64 h76 h79 h80 h84 h88 h103 h106 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s31099 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,Z7735,(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z4696,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1834,(R Z5606 u126 126),Z1834,Z1834⟩,⟨(R u113 Z2557 113),Z6771,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3874,Z7824,(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1244 84) 88),Z4845,(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨Z1975,(R Z5741 u126 126),Z1975,Z1975⟩,⟨(R u103 Z2821 103),Z6907,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 Z371 16),Z4148,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1409,(R Z5125 u126 126),Z1409,Z1409⟩,⟨Z2160,(R Z6025 u64 64),Z2160,Z2160⟩,⟨Z3019,Z7261,Z3019,Z3019⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4506 u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5463,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 Z2330 45),(R Z6568 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3333,Z7543,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3712,Z7754,(R u65 Z30 65)⟩,⟨(R u93 Z1088 93),Z4756,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1853,(R Z5645 u126 126),Z1853,Z1853⟩,⟨(R u113 Z2612 113),Z6831,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z262,Z3990,(R Z7848 u64 64),Z262⟩,⟨Z1309,Z4867,Z1309,Z1309⟩,⟨(R (R u103 Z2029 103) u111 111),Z5778,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2868,Z6988,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z446 65),Z4176,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1444 84),Z5147,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2225,(R Z6232 u64 64),Z2225,Z2225⟩,⟨(R u60 Z3061 60),(R Z7282 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4538,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R Z1655 u80 80),(R Z5508 u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2394 45),Z6632,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3456,Z7607,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R Z7775 u64 64),(R u65 Z64 65)⟩,⟨(R u88 Z1135 88),(R Z4806 u106 106),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u45 Z1879 45),Z5671,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2682 49),Z6849,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z293,Z4012,Z293,Z293⟩,⟨Z1346,Z4894,Z1346,Z1346⟩,⟨(R u103 Z2057 103),(R Z5838 u106 106),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2916,(R Z7030 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4352,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u93 Z1489 93),(R (R Z5176 u106 106) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6392,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R Z3179 u64 64),Z7357,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4576,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1751,Z5533,Z1751,Z1751⟩,⟨(R u113 Z2507 113),Z6681,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3534,Z7698,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3825,Z7799,(R u1 Z102 1)⟩,⟨(R u88 Z1177 88),Z4825,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1948,Z5713,Z1948,Z1948⟩,⟨Z2763,Z6866,Z2763,Z2763⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),(R Z4043 u126 126),(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨Z1375,(R Z5100 u126 126),Z1375,Z1375⟩,⟨Z2074,Z5968,Z2074,Z2074⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7239,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R Z4443 u106 106),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u29 Z1509 29),Z5438,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2299 45),Z6512,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3263 u111 111),(R Z7391 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z953,Z4619,Z953,Z953⟩,⟨Z1818,(R Z5571 u106 106),Z1818,Z1818⟩,⟨(R u49 Z2524 49),Z6737,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3596,Z7718,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3671,(R Z7740 u64 64),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z4707,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1838,(R Z5615 u126 126),Z1838,Z1838⟩,⟨(R u49 Z2576 49),Z6797,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3878,(R Z7831 u64 64),(R Z189 u76 76)⟩,⟨(R u88 Z1251 88),Z4850,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R u103 Z2007 103),Z5746,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2830 103),Z6911,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u88 Z385 88),Z4155,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1414,(R Z5131 u106 106),Z1414,Z1414⟩,⟨Z2209,Z6080,Z2209,Z2209⟩,⟨Z3043,Z7265,Z3043,Z3043⟩⟩,⟨⟨(R u16 Z682 16),Z4515,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1592 93),Z5472,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2334 45),Z6580,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3341,(R Z7560 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3718,Z7760,Z35⟩,⟨Z1114,(R Z4761 u106 106),Z1114,Z1114⟩,⟨Z1858,Z5653,Z1858,Z1858⟩,⟨(R u113 Z2616 113),Z6835,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z275,Z3995,Z275,Z275⟩,⟨Z1321,Z4872,Z1321,Z1321⟩,⟨Z2043,Z5785,Z2043,Z2043⟩,⟨(R u88 Z2873 88),Z6999,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z459,Z4186,Z459,Z459⟩,⟨(R u29 Z1469 29),Z5152,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2236 u111 111),Z6268,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u60 Z3068 60),(R Z7291 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),(R Z4548 u126 126),(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5515,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2456 u64 64),Z6644,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3491,Z7616,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3767,Z7780,(R u65 Z68 65)⟩,⟨Z1146,(R Z4811 u126 126),Z1146,Z1146⟩,⟨(R u109 Z1906 109),(R (R Z5691 u106 106) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),Z6853,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z297,(R Z4022 u106 106),Z297,Z297⟩,⟨Z1352,Z4900,Z1352,Z1352⟩,⟨(R u103 Z2061 103),(R Z5849 u106 106),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u113 Z2933 113),(R Z7127 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4363 u126 126),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1495 93),(R Z5181 u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u12 Z2257 12),Z6416,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3183,Z7364,Z3183,Z3183⟩⟩,⟨⟨(R Z905 u20 20),Z4588,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1762 u106 106),Z5538,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2511 113),(R Z6687 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3555,Z7705,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,Z7803,(R u65 Z116 65)⟩,⟨Z1190,(R Z4831 u106 106),Z1190,Z1190⟩,⟨Z1957,Z5719,Z1957,Z1957⟩,⟨(R Z2782 u126 126),Z6870,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4048,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1383,Z5106,Z1383,Z1383⟩,⟨Z2083,Z5989,Z2083,Z2083⟩,⟨(R (R Z2997 u106 106) u126 126),Z7243,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R u12 Z575 12),Z4452,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1529 93),(R Z5447 u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2305 45),Z6528,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3310,Z7493,Z3310,Z3310⟩⟩,⟨⟨(R u84 Z967 84),(R Z4659 u106 106),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1822,(R Z5579 u126 126),Z1822,Z1822⟩,⟨(R u49 Z2529 49),Z6753,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3616,(R Z7722 u64 64),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,Z7745,(R u65 Z22 65)⟩,⟨(R u84 Z1039 84),(R Z4716 u126 126),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1845,Z5621,Z1845,Z1845⟩,⟨(R u49 Z2588 49),Z6803,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3882,(R Z7836 u64 64),(R u65 Z226 65)⟩,⟨Z1278,Z4855,Z1278,Z1278⟩,⟨(R u103 Z2015 103),Z5756,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2841,Z6960,Z2841,Z2841⟩⟩,⟨⟨Z392,(R Z4164 u106 106),Z392,Z392⟩,⟨(R u60 Z1420 60),Z5137,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2213,Z6120,Z2213,Z2213⟩,⟨(R Z3048 u124 124),(R Z7271 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z4525 u106 106),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1606,Z5480,Z1606,Z1606⟩,⟨(R u45 Z2338 45),Z6596,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3357,Z7585,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3724,(R Z7767 u64 64),(R u1 Z39 1)⟩,⟨(R u88 Z1122 88),(R Z4766 u126 126),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1862,Z5658,Z1862,Z1862⟩,⟨(R u60 Z2645 60),Z6840,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z284,Z4002,Z284,Z284⟩,⟨Z1327,(R Z4884 u106 106),Z1327,Z1327⟩,⟨Z2047,(R Z5801 u106 106),Z2047,Z2047⟩,⟨(R u88 Z2881 88),Z7009,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z478,Z4327,Z478,Z478⟩,⟨(R u29 Z1474 29),(R Z5158 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2241 u111 111),(R Z6292 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7323,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z4555,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5521,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2478,Z6656,Z2478,Z2478⟩,⟨Z3500,Z7688,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z87,Z3794,Z7785,Z87⟩,⟨Z1165,Z4815,Z1165,Z1165⟩,⟨Z1925,(R Z5700 u126 126),Z1925,Z1925⟩,⟨Z2742,Z6857,Z2742,Z2742⟩⟩,⟨⟨(R Z321 u15 15),Z4028,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1356,Z5090,Z1356,Z1356⟩,⟨(R u103 Z2065 103),(R Z5864 u126 126),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u60 Z2950 60),(R Z7166 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u79 Z557 79),Z4384,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1501 29),Z5186,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2273,Z6436,Z2273,Z2273⟩,⟨(R Z3233 u64 64),Z7372,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u84 Z920 84),Z4603,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1788 u39 39),Z5546,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2515 113),(R Z6700 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3569,Z7709,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,Z7809,(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),(R Z4836 u126 126),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1964,Z5724,Z1964,Z1964⟩,⟨(R Z2786 u126 126),Z6875,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z354,Z4134,Z354,Z354⟩,⟨Z1390,Z5111,Z1390,Z1390⟩,⟨(R u109 Z2128 109),Z6000,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3002 60),Z7248,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4463 u126 126),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1553,Z5453,Z1553,Z1553⟩,⟨(R u109 Z2314 109),Z6536,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3314 u126 126),Z7523,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u84 Z1017 84),Z4675,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1826,Z5593,Z1826,Z1826⟩,⟨(R u113 Z2549 113),Z6757,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3632,(R Z7726 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,Z7749,(R u65 Z26 65)⟩,⟨(R u29 Z1057 29),(R Z4732 u126 126),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1849,(R Z5634 u106 106),Z1849,Z1849⟩,⟨(R u113 Z2602 113),Z6810,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3886,Z7844,(R u65 Z239 65)⟩,⟨(R u93 Z1293 93),(R Z4861 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z5770 u106 106),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6984,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z429,Z4171,Z429,Z429⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5142,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨Z2218,Z6192,Z2218,Z2218⟩,⟨(R u60 Z3054 60),(R Z7277 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u79 Z767 79),Z4531,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u88 Z1641 88),Z5499,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u109 Z2364 109),Z6612,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3385,(R Z7596 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,Z7771,(R u1 Z44 1)⟩,⟨Z1128,Z4801,Z1128,Z1128⟩,⟨Z1867,(R Z5665 u106 106),Z1867,Z1867⟩,⟨(R u84 Z2667 84),Z6845,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z289,Z4007,Z289,Z289⟩,⟨Z1337,Z4889,Z1337,Z1337⟩,⟨(R Z2051 u39 39),(R Z5809 u126 126),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u88 Z2885 88),Z7016,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4343 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1484 93),Z5164,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2245 60),Z6372,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7353,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4567,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1730,Z5527,Z1730,Z1730⟩,⟨(R (R Z2485 u80 80) u111 111),(R Z6672 u64 64),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨Z3527,Z7692,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3801,(R Z7795 u64 64),(R u1 Z91 1)⟩,⟨(R Z1171 u24 24),Z4820,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1940,Z5708,Z1940,Z1940⟩,⟨Z2750,Z6861,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z328 79),Z4034,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1360,(R Z5095 u106 106),Z1360,Z1360⟩,⟨Z2070,Z5874,Z2070,Z2070⟩,⟨(R u60 Z2959 60),(R Z7187 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u12 Z567 12),Z4427,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1505 29),Z5425,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6496,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3242,Z7383,Z3242,Z3242⟩⟩,⟨⟨Z926,Z4608,Z926,Z926⟩,⟨(R u103 Z1797 103),Z5553,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2519 113),Z6720,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3578,Z7713,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z141,Z3863,Z7818,Z141⟩,⟨(R u88 (R u84 Z1238 84) 88),Z4840,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1971,(R (R Z5736 u106 106) u126 126),Z1971,Z1971⟩,⟨Z2802,Z6881,Z2802,Z2802⟩⟩,⟨⟨(R u16 Z362 16),Z4142,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1402,Z5118,Z1402,Z1402⟩,⟨Z2156,Z6012,Z2156,Z2156⟩,⟨(R u60 Z3006 60),(R Z7256 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z4491,(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨(R u29 Z1564 29),Z5458,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2323 109),Z6548,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3319,Z7533,Z3319,Z3319⟩⟩,⟨⟨(R u84 Z1023 84),(R Z4688 u126 126),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1830,(R Z5601 u106 106),Z1830,Z1830⟩,⟨(R u113 Z2553 113),(R Z6763 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3641,(R Z7731 u64 64),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,Z7736,(R u1 Z4 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R Z4702 u126 126),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1835,Z5607,Z1835,Z1835⟩,⟨(R u113 Z2558 113),Z6772,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3875,Z7825,(R u84 Z177 84)⟩,⟨(R u88 (R u84 Z1245 84) 88),(R Z4847 u126 126),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z1976,Z5742,Z1976,Z1976⟩,⟨Z2822,Z6908,Z2822,Z2822⟩⟩,⟨⟨Z380,Z4151,Z380,Z380⟩,⟨Z1410,Z5127,Z1410,Z1410⟩,⟨Z2162,(R Z6028 u64 64),Z2162,Z2162⟩,⟨Z3037,Z7262,Z3037,Z3037⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4507 u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1583 93),Z5468,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2331 45),Z6572,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3335,Z7544,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,Z7756,(R u65 Z31 65)⟩,⟨Z1091,Z4757,Z1091,Z1091⟩,⟨Z1854,Z5646,Z1854,Z1854⟩,⟨(R u113 Z2613 113),Z6832,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z263,Z3991,(R Z7852 u64 64),Z263⟩,⟨Z1311,(R Z4869 u106 106),Z1311,Z1311⟩,⟨Z2030,(R Z5781 u126 126),Z2030,Z2030⟩,⟨(R u88 Z2870 88),Z6990,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4182 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1450 84),Z5148,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2230,Z6244,Z2230,Z2230⟩,⟨(R u60 Z3062 60),Z7284,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4539,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5510,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2435,Z6633,Z2435,Z2435⟩,⟨Z3458,Z7609,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,Z7776,(R u65 Z65 65)⟩,⟨(R u88 Z1136 88),Z4807,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u45 Z1880 45),Z5675,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2694 49),Z6850,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z294,Z4014,Z294,Z294⟩,⟨Z1347,(R Z4896 u126 126),Z1347,Z1347⟩,⟨(R u103 Z2058 103),(R Z5843 u106 106),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u113 Z2921 113),(R Z7035 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,Z4354,Z512,Z512⟩,⟨(R u93 Z1490 93),(R Z5177 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2254 60),Z6396,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3180 u64 64),(R Z7361 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4583 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1759 u106 106),(R Z5535 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2508 113),Z6683,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3536,Z7699,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3826,Z7800,(R u1 Z103 1)⟩,⟨(R u88 Z1180 88),Z4827,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1949,(R Z5715 u126 126),Z1949,Z1949⟩,⟨Z2772,Z6867,Z2772,Z2772⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z4044 u126 126),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1378,Z5101,Z1378,Z1378⟩,⟨Z2075,Z5976,Z2075,Z2075⟩,⟨(R (R Z2994 u124 124) u126 126),Z7240,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),(R Z4444 u106 106),(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u29 Z1510 29),Z5439,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2301 45),Z6516,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3298,(R Z7394 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R Z958 u20 20),(R Z4651 u106 106),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1819,Z5572,Z1819,Z1819⟩,⟨(R u49 Z2525 49),Z6746,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3613,Z7719,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,Z7741,(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z4708,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1839,Z5616,Z1839,Z1839⟩,⟨(R u49 Z2578 49),Z6798,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3879,(R Z7832 u64 64),(R u1 Z195 1)⟩,⟨Z1254,(R Z4852 u106 106),Z1254,Z1254⟩,⟨(R u103 Z2009 103),(R Z5748 u126 126),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2833 103),Z6912,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z386,Z4156,Z386,Z386⟩,⟨(R u12 Z1416 12),Z5132,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2210,Z6083,Z2210,Z2210⟩,⟨Z3044,Z7266,Z3044,Z3044⟩⟩,⟨⟨Z696,Z4516,Z696,Z696⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5474 u106 106),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2335 45),Z6584,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3351,(R Z7565 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,Z7761,(R u1 Z36 1)⟩,⟨(R Z1116 u24 24),Z4762,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1859,Z5654,Z1859,Z1859⟩,⟨(R u113 Z2617 113),Z6836,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z277,Z3996,Z277,Z277⟩,⟨Z1322,(R Z4874 u126 126),Z1322,Z1322⟩,⟨Z2044,(R Z5788 u126 126),Z2044,Z2044⟩,⟨(R u88 Z2875 88),Z7001,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u12 Z471 12),Z4187,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1470 29),Z5153,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2237 u111 111),Z6272,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u60 Z3072 60),(R Z7292 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 Z791 16),Z4549,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5516,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2472,Z6648,Z2472,Z2472⟩,⟨Z3495,Z7625,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R Z7781 u64 64),(R u65 Z69 65)⟩,⟨Z1148,Z4812,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5692 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2720 113),Z6854,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z298,(R Z4023 u106 106),Z298,Z298⟩,⟨Z1353,(R Z4903 u126 126),Z1353,Z1353⟩,⟨(R u103 Z2062 103),Z5853,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u113 Z2934 113),Z7149,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z554,(R Z4364 u126 126),Z554,Z554⟩,⟨(R u93 Z1497 93),Z5182,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6420,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3211,(R Z7369 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z906 u20 20),(R Z4595 u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1763 u106 106),(R Z5540 u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2512 113),(R Z6688 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3563,Z7706,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3833,Z7805,(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z4832,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1960,Z5720,Z1960,Z1960⟩,⟨Z2783,Z6871,Z2783,Z2783⟩⟩,⟨⟨(R u103 Z345 103),Z4130,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1384,(R Z5108 u106 106),Z1384,Z1384⟩,⟨(R u45 Z2084 45),Z5992,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7245,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4454,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u93 Z1531 93),Z5448,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2306 45),(R Z6529 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7514,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z4666 u106 106) u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1823,Z5580,Z1823,Z1823⟩,⟨(R u49 Z2530 49),Z6754,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3617,Z7723,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3679,Z7746,(R u65 Z23 65)⟩,⟨Z1042,Z4719,Z1042,Z1042⟩,⟨Z1846,(R Z5623 u126 126),Z1846,Z1846⟩,⟨(R u49 Z2589 49),(R Z6805 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3883,Z7840,(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),(R Z4857 u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2016 103),Z5757,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2843,Z6965,Z2843,Z2843⟩⟩,⟨⟨(R u88 Z395 88),Z4166,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5138,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨Z2214,Z6128,Z2214,Z2214⟩,⟨(R Z3049 u124 124),Z7272,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z4526 u106 106),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u16 Z1612 16),(R Z5490 u106 106),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u45 Z2339 45),(R Z6600 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3359,(R Z7587 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R Z7768 u64 64),(R u1 Z41 1)⟩,⟨(R u88 Z1124 88),Z4767,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1864,Z5659,Z1864,Z1864⟩,⟨(R Z2651 u20 20),Z6841,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z286,Z4003,Z286,Z286⟩,⟨Z1330,(R Z4885 u106 106),Z1330,Z1330⟩,⟨Z2048,Z5802,Z2048,Z2048⟩,⟨(R u88 Z2882 88),Z7011,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z491,Z4332,Z491,Z491⟩,⟨(R u29 Z1475 29),Z5159,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2242,Z6352,Z2242,Z2242⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7331 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4556,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1712,Z5522,Z1712,Z1712⟩,⟨(R Z2482 u111 111),Z6660,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3501,Z7689,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z3795,(R Z7786 u64 64),Z88⟩,⟨Z1167,Z4816,Z1167,Z1167⟩,⟨Z1930,Z5701,Z1930,Z1930⟩,⟨Z2743,Z6858,Z2743,Z2743⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z4030,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1357,Z5091,Z1357,Z1357⟩,⟨(R u103 Z2066 103),Z5865,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2952,Z7181,Z2952,Z2952⟩⟩,⟨⟨Z558,(R Z4414 u126 126),Z558,Z558⟩,⟨(R u29 Z1502 29),(R Z5188 u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6440,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3234 u64 64),(R Z7376 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u84 Z923 84),Z4604,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1789,Z5547,Z1789,Z1789⟩,⟨(R u113 Z2516 113),Z6704,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3572,Z7710,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,Z7810,(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1233 84) 88),Z4837,(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨Z1967,(R Z5732 u106 106),Z1967,Z1967⟩,⟨Z2787,Z6876,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z355 16),Z4135,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1394,(R Z5113 u126 126),Z1394,Z1394⟩,⟨(R Z2133 u106 106),Z6001,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3003 60),Z7249,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u12 Z580 12),Z4470,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1554 29),Z5454,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2315 109),Z6540,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3315 u124 124),Z7525,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z4676,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1827,Z5594,Z1827,Z1827⟩,⟨(R u113 Z2550 113),Z6758,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3633,Z7727,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,Z7751,(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),Z4753,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,(R (R Z5636 u106 106) u126 126),Z1850,Z1850⟩,⟨(R u113 Z2603 113),(R Z6817 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3978,(R Z7845 u64 64),(R Z244 u77 77)⟩,⟨(R u93 Z1299 93),Z4863,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R Z5772 u106 106) u126 126),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6985,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4172,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5143,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨Z2219,Z6212,Z2219,Z2219⟩,⟨(R u60 Z3055 60),Z7278,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4534,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u88 Z1643 88),(R Z5501 u126 126),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2381 u106 106) u126 126),Z6620,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3403,Z7597,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,Z7772,(R u1 Z45 1)⟩,⟨(R u88 Z1132 88),Z4802,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1868,Z5666,Z1868,Z1868⟩,⟨(R u84 Z2670 84),Z6846,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z290,Z4008,Z290,Z290⟩,⟨Z1341,Z4890,Z1341,Z1341⟩,⟨(R Z2053 u39 39),Z5810,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u88 Z2886 88),Z7017,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4347,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1485 93),(R Z5172 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u12 Z2246 12),Z6380,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7354,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4571,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1735,Z5528,Z1735,Z1735⟩,⟨(R (R Z2486 u80 80) u111 111),Z6676,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨Z3528,Z7694,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R Z7796 u64 64),(R u1 Z92 1)⟩,⟨(R Z1172 u24 24),Z4821,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1943,(R Z5710 u106 106),Z1943,Z1943⟩,⟨Z2754,(R Z6862 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u79 Z331 79),Z4035,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1368,Z5096,Z1368,Z1368⟩,⟨Z2071,Z5938,Z2071,Z2071⟩,⟨(R u60 Z2961 60),Z7207,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u12 Z568 12),Z4432,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1506 29),Z5426,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6500,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3246,Z7386,Z3246,Z3246⟩⟩,⟨⟨Z927,(R Z4614 u126 126),Z927,Z927⟩,⟨(R u103 Z1808 103),Z5554,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2521 113),Z6722,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3589,Z7715,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3866,Z7820,(R u12 Z150 12)⟩,⟨(R u88 (R u84 Z1239 84) 88),(R Z4842 u106 106),(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨Z1972,(R Z5737 u106 106),Z1972,Z1972⟩,⟨(R Z2808 u39 39),(R Z6882 u64 64),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u16 Z364 16),Z4143,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1406,(R Z5120 u106 106),Z1406,Z1406⟩,⟨Z2157,Z6016,Z2157,Z2157⟩,⟨(R u60 Z3009 60),Z7257,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z4495,(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u29 Z1566 29),Z5459,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2325 109),Z6552,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3320,Z7539,Z3320,Z3320⟩⟩,⟨⟨(R u84 Z1024 84),Z4691,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1831,Z5602,Z1831,Z1831⟩,⟨(R u113 Z2554 113),Z6766,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3642,(R Z7732 u64 64),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3653,Z7738,(R u1 Z11 1)⟩,⟨(R u84 Z1029 84),(R Z4703 u126 126),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1836,(R Z5610 u106 106),Z1836,Z1836⟩,⟨Z2574,Z6774,Z2574,Z2574⟩⟩,⟨⟨(R u84 Z183 84),Z3876,(R Z7826 u64 64),(R u84 Z183 84)⟩,⟨(R u88 (R u84 Z1246 84) 88),Z4848,(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨(R u103 Z2004 103),Z5743,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2823 103),Z6909,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u88 Z382 88),Z4152,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1411,Z5128,Z1411,Z1411⟩,⟨Z2189,Z6052,Z2189,Z2189⟩,⟨Z3038,Z7263,Z3038,Z3038⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4508 u126 126),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1590 93),Z5469,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2332 45),Z6573,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3337,(R Z7545 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,Z7757,(R u65 Z32 65)⟩,⟨Z1095,Z4758,Z1095,Z1095⟩,⟨Z1855,(R Z5648 u126 126),Z1855,Z1855⟩,⟨(R u113 Z2614 113),Z6833,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z267,Z3992,Z267,Z267⟩,⟨Z1315,Z4870,Z1315,Z1315⟩,⟨Z2041,Z5782,Z2041,Z2041⟩,⟨Z2871,(R Z6991 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z452 65),(R Z4183 u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5150 u106 106),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2231,Z6252,Z2231,Z2231⟩,⟨(R u60 Z3066 60),Z7285,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),(R Z4546 u126 126),(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5511,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u16 Z2444 16),Z6635,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3488,Z7610,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,Z7777,(R u65 Z66 65)⟩,⟨(R u88 Z1137 88),Z4808,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5679,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2705,Z6851,Z2705,Z2705⟩⟩,⟨⟨Z295,Z4015,Z295,Z295⟩,⟨Z1349,Z4897,Z1349,Z1349⟩,⟨(R u103 Z2059 103),(R (R Z5845 u106 106) u126 126),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u113 Z2927 113),(R Z7067 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z522 12),Z4356,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1492 93),Z5178,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u12 Z2255 12),(R Z6400 u64 64),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3181 u64 64),Z7362,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z883,(R Z4584 u126 126),Z883,Z883⟩,⟨(R Z1760 u106 106),Z5536,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2509 113),Z6684,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3538,Z7702,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3827,Z7801,(R u1 Z104 1)⟩,⟨(R u88 Z1181 88),Z4828,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1951,Z5716,Z1951,Z1951⟩,⟨Z2776,(R Z6868 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u103 Z342 103),Z4046,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1380,Z5104,Z1380,Z1380⟩,⟨Z2076,Z5980,Z2076,Z2076⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7241,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u12 Z573 12),Z4447,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1527 93),(R Z5441 u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2302 45),Z6520,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3299,(R Z7396 u64 64),Z3299,Z3299⟩⟩,⟨⟨(R Z959 u20 20),(R Z4655 u106 106),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1820,Z5576,Z1820,Z1820⟩,⟨(R u49 Z2526 49),(R Z6747 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3614,Z7720,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3674,Z7742,(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R Z4714 u126 126),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1840,(R Z5618 u106 106),Z1840,Z1840⟩,⟨(R u49 Z2579 49),Z6799,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z218,Z3880,Z7834,Z218⟩,⟨(R u29 Z1255 29),Z4853,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2010 103),Z5749,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2835,Z6914,Z2835,Z2835⟩⟩,⟨⟨(R u88 Z389 88),(R Z4162 u106 106),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u60 Z1417 60),Z5133,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2211,Z6084,Z2211,Z2211⟩,⟨(R Z3046 u124 124),Z7267,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z715,Z4518,Z715,Z715⟩,⟨(R u93 Z1594 93),Z5476,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2336 45),Z6588,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3352,Z7580,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3721,(R Z7762 u64 64),(R u1 Z37 1)⟩,⟨(R Z1117 u24 24),Z4763,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1860,(R Z5656 u106 106),Z1860,Z1860⟩,⟨Z2626,(R Z6838 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z281,Z3998,Z281,Z281⟩,⟨Z1323,Z4875,Z1323,Z1323⟩,⟨Z2045,(R Z5797 u106 106),Z2045,Z2045⟩,⟨(R u88 Z2876 88),Z7002,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u12 Z472 12),Z4188,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1471 29),(R Z5155 u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2238 u111 111),Z6284,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7312,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u16 Z792 16),Z4550,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5517,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2473,(R Z6649 u64 64),Z2473,Z2473⟩,⟨Z3496,(R Z7626 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,Z7782,(R u65 Z70 65)⟩,⟨Z1160,Z4813,Z1160,Z1160⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5693,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2734,(R Z6855 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z299,(R Z4024 u106 106),Z299,Z299⟩,⟨Z1354,Z5088,Z1354,Z1354⟩,⟨(R u103 Z2063 103),(R Z5855 u126 126),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2942,Z7150,Z2942,Z2942⟩⟩,⟨⟨(R u79 Z555 79),Z4378,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5183,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6428,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3229,Z7370,Z3229,Z3229⟩⟩,⟨⟨(R Z907 u20 20),Z4599,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1765,Z5541,Z1765,Z1765⟩,⟨(R u113 Z2513 113),Z6692,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3564,Z7707,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,Z7806,(R u65 Z125 65)⟩,⟨(R u88 Z1229 88),Z4833,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1962,Z5721,Z1962,Z1962⟩,⟨(R Z2784 u126 126),Z6872,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4131,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1385,Z5109,Z1385,Z1385⟩,⟨(R u109 Z2121 109),Z5993,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,Z7246,Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4455,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u93 Z1532 93),Z5449,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2308 45),(R Z6532 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7521 u64 64),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z988,(R (R Z4667 u106 106) u126 126),Z988,Z988⟩,⟨Z1824,(R Z5586 u126 126),Z1824,Z1824⟩,⟨(R u49 Z2531 49),Z6755,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3619,Z7724,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,(R Z7747 u64 64),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),(R Z4730 u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,Z5624,Z1847,Z1847⟩,⟨(R u49 Z2590 49),Z6807,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3884,(R Z7841 u64 64),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),Z4858,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2019 103),Z5760,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2846,Z6982,Z2846,Z2846⟩⟩,⟨⟨(R u88 Z398 88),Z4167,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u12 Z1425 12),Z5139,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2215,Z6148,Z2215,Z2215⟩,⟨(R Z3050 u124 124),Z7273,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z4527 u106 106),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5494,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2357 109),Z6604,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3366,Z7589,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,Z7769,(R u1 Z42 1)⟩,⟨(R u88 Z1125 88),Z4799,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1865,(R Z5661 u126 126),Z1865,Z1865⟩,⟨(R u84 Z2661 84),Z6842,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z287,Z4004,Z287,Z287⟩,⟨Z1335,(R (R Z4887 u106 106) u126 126),Z1335,Z1335⟩,⟨Z2049,Z5806,Z2049,Z2049⟩,⟨Z2883,Z7012,Z2883,Z2883⟩⟩,⟨⟨Z502,Z4334,Z502,Z502⟩,⟨(R u29 Z1477 29),Z5161,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2243,Z6360,Z2243,Z2243⟩,⟨Z3105,Z7345,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z797 16),(R Z4563 u106 106),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1723,(R Z5525 u106 106),Z1723,Z1723⟩,⟨(R (R Z2483 u80 80) u111 111),Z6664,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨Z3505,Z7690,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,Z7789,(R u1 Z89 1)⟩,⟨(R Z1169 u24 24),Z4817,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1936,(R Z5703 u126 126),Z1936,Z1936⟩,⟨Z2748,Z6859,Z2748,Z2748⟩⟩,⟨⟨(R Z323 u39 39),Z4031,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1358,Z5092,Z1358,Z1358⟩,⟨Z2067,(R Z5868 u126 126),Z2067,Z2067⟩,⟨(R u60 Z2957 60),Z7182,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4415 u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1503 29),Z5189,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6444,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R Z3235 u64 64),Z7377,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u84 Z924 84),Z4606,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1791 u39 39),(R Z5549 u126 126),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2517 113),(R Z6708 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3574,(R Z7711 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R Z7811 u64 64),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z4838,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1968,(R Z5733 u106 106),Z1968,Z1968⟩,⟨Z2791,(R Z6877 u64 64),Z2791,Z2791⟩⟩,⟨⟨(R u16 Z358 16),Z4136,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1395,Z5116,Z1395,Z1395⟩,⟨Z2145,Z6004,Z2145,Z2145⟩,⟨(R u60 Z3004 60),Z7250,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u12 Z581 12),Z4471,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1555 29),Z5455,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2316 109),Z6541,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7530 u64 64),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z4679,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1828,Z5598,Z1828,Z1828⟩,⟨(R u113 Z2551 113),Z6759,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3635,(R Z7729 u64 64),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3708,Z7752,(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),Z4754,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1851,Z5639,Z1851,Z1851⟩,⟨(R u113 Z2604 113),Z6829,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,Z3979,Z7846,Z247⟩,⟨Z1304,Z4864,Z1304,Z1304⟩,⟨(R (R u103 Z2027 103) u111 111),Z5774,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6986,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4174,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1440,Z5144,Z1440,Z1440⟩,⟨Z2223,Z6224,Z2223,Z2223⟩,⟨(R u60 Z3056 60),Z7280,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4535,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u88 Z1647 88),Z5502,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u45 Z2383 45),Z6624,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3434,(R Z7604 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,Z7773,(R u65 Z62 65)⟩,⟨(R u88 Z1133 88),Z4803,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1869,Z5667,Z1869,Z1869⟩,⟨(R u84 Z2673 84),(R Z6847 u64 64),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z291,Z4010,Z291,Z291⟩,⟨Z1343,(R Z4892 u126 126),Z1343,Z1343⟩,⟨(R Z2054 u39 39),Z5813,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2887,Z7028,Z2887,Z2887⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4350,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1486 93),(R Z5173 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u12 Z2249 12),Z6384,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7355,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4572,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,Z5531,Z1736,Z1736⟩,⟨(R u49 Z2505 49),Z6679,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3531,(R Z7696 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3818,Z7797,(R u1 Z100 1)⟩,⟨(R Z1173 u24 24),Z4822,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1945,Z5711,Z1945,Z1945⟩,⟨Z2757,Z6863,Z2757,Z2757⟩⟩,⟨⟨(R u103 Z333 103),Z4036,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1369,Z5097,Z1369,Z1369⟩,⟨Z2072,Z5956,Z2072,Z2072⟩,⟨(R u60 Z2962 60),Z7209,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u12 Z569 12),Z4435,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1507 29),Z5432,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2297 45),Z6504,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3260 u111 111),(R Z7387 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z934,(R Z4615 u126 126),Z934,Z934⟩,⟨(R u103 Z1809 103),Z5558,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2522,Z6725,Z2522,Z2522⟩,⟨Z3591,Z7716,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3868,Z7821,(R u12 Z152 12)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z4843,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1973,Z5738,Z1973,Z1973⟩,⟨Z2809,(R Z6883 u64 64),Z2809,Z2809⟩⟩,⟨⟨Z366,Z4146,Z366,Z366⟩,⟨Z1407,Z5122,Z1407,Z1407⟩,⟨Z2158,Z6020,Z2158,Z2158⟩,⟨Z3012,Z7258,Z3012,Z3012⟩⟩,⟨⟨(R u12 Z585 12),Z4496,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1568 29),Z5460,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6560,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3325,Z7540,Z3325,Z3325⟩⟩,⟨⟨(R u84 Z1025 84),Z4694,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1832,Z5603,Z1832,Z1832⟩,⟨(R u113 Z2555 113),Z6769,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3644,Z7733,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3656,Z7739,(R u1 Z12 1)⟩,⟨(R u84 Z1030 84),(R Z4704 u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1837,Z5612,Z1837,Z1837⟩,⟨Z2575,(R Z6778 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u84 Z186 84),Z3877,Z7830,(R u84 Z186 84)⟩,⟨(R u88 Z1247 88),Z4849,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u103 Z2006 103),(R Z5745 u126 126),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2827 103),Z6910,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z383,Z4154,Z383,Z383⟩,⟨Z1413,Z5129,Z1413,Z1413⟩,⟨Z2197,Z6060,Z2197,Z2197⟩,⟨Z3042,(R Z7264 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z671,Z4514,Z671,Z671⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5471 u126 126),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2333 45),Z6576,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3339,Z7559,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R Z7758 u64 64),(R u65 Z34 65)⟩,⟨Z1101,Z4759,Z1101,Z1101⟩,⟨Z1857,Z5649,Z1857,Z1857⟩,⟨(R u113 Z2615 113),Z6834,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z269,Z3994,Z269,Z269⟩,⟨Z1316,Z4871,Z1316,Z1316⟩,⟨Z2042,(R Z5784 u126 126),Z2042,Z2042⟩,⟨Z2872,Z6994,Z2872,Z2872⟩⟩,⟨⟨(R Z455 u77 77),(R Z4184 u126 126),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1468 29),Z5151,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2235,Z6260,Z2235,Z2235⟩,⟨(R u60 Z3067 60),(R Z7286 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R Z4547 u126 126),(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5514 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u16 Z2453 16),Z6636,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3489,Z7615,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3765,Z7779,(R u65 Z67 65)⟩,⟨Z1139,Z4809,Z1139,Z1139⟩,⟨(R u109 Z1905 109),(R Z5689 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),Z6852,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z296,Z4016,Z296,Z296⟩,⟨Z1350,(R Z4899 u126 126),Z1350,Z1350⟩,⟨(R u103 Z2060 103),(R (R Z5848 u106 106) u126 126),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u113 Z2928 113),Z7087,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4362 u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1493 93),Z5179,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2256 60),Z6408,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3182 u64 64),Z7363,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z901,Z4587,Z901,Z901⟩,⟨Z1761,Z5537,Z1761,Z1761⟩,⟨(R u113 Z2510 113),(R Z6685 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3540,(R Z7704 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R Z7802 u64 64),(R u65 Z115 65)⟩,⟨(R u88 Z1184 88),Z4829,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1956,(R Z5718 u106 106),Z1956,Z1956⟩,⟨(R Z2781 u126 126),Z6869,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u79 Z343 79),Z4047,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1382,Z5105,Z1382,Z1382⟩,⟨Z2082,Z5988,Z2082,Z2082⟩,⟨(R (R Z2996 u106 106) u124 124),Z7242,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u12 Z574 12),Z4451,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1528 93),Z5445,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2303 45),Z6524,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3300,(R Z7397 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R Z960 u20 20),(R Z4656 u106 106),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1821,Z5577,Z1821,Z1821⟩,⟨(R u49 Z2528 49),Z6748,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3615,Z7721,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,Z7743,(R u65 Z21 65)⟩,⟨(R u84 Z1035 84),(R Z4715 u126 126),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1844,Z5620,Z1844,Z1844⟩,⟨(R u49 Z2587 49),Z6800,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,Z7835,(R u65 Z221 65)⟩,⟨(R u29 Z1266 29),Z4854,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2013 103),(R Z5752 u126 126),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2840,(R Z6931 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u88 Z391 88),(R Z4163 u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u12 Z1419 12),Z5134,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2212,Z6092,Z2212,Z2212⟩,⟨(R Z3047 u124 124),Z7269,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4519,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5479 u126 126),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 Z2337 45),Z6592,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3353,Z7581,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R Z7765 u64 64),(R u1 Z38 1)⟩,⟨(R Z1119 u24 24),Z4764,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1861,Z5657,Z1861,Z1861⟩,⟨Z2628,Z6839,Z2628,Z2628⟩⟩,⟨⟨Z282,Z3999,Z282,Z282⟩,⟨Z1324,(R Z4883 u106 106),Z1324,Z1324⟩,⟨Z2046,(R Z5798 u106 106),Z2046,Z2046⟩,⟨Z2877,Z7003,Z2877,Z2877⟩⟩,⟨⟨(R u12 Z475 12),Z4318,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1473 29),Z5156,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2240 u111 111),Z6288,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7319 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z4551,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5520,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2475,(R Z6652 u64 64),Z2475,Z2475⟩,⟨Z3498,(R Z7631 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,Z7784,(R u65 Z71 65)⟩,⟨Z1161,Z4814,Z1161,Z1161⟩,⟨Z1924,Z5698,Z1924,Z1924⟩,⟨Z2738,Z6856,Z2738,Z2738⟩⟩,⟨⟨Z300,Z4027,Z300,Z300⟩,⟨Z1355,Z5089,Z1355,Z1355⟩,⟨(R u103 Z2064 103),Z5856,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2946,Z7165,Z2946,Z2946⟩⟩,⟨⟨(R u79 Z556 79),Z4379,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,(R Z5185 u126 126),Z1500,Z1500⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6432,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R Z3232 u64 64),Z7371,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z908,Z4602,Z908,Z908⟩,⟨(R Z1786 u39 39),(R Z5544 u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2514 113),Z6696,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3566,Z7708,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R Z7807 u64 64),(R u65 Z126 65)⟩,⟨(R u88 Z1231 88),Z4834,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1963,(R Z5723 u126 126),Z1963,Z1963⟩,⟨(R Z2785 u126 126),(R Z6873 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z353,Z4132,Z353,Z353⟩,⟨Z1389,Z5110,Z1389,Z1389⟩,⟨(R u109 Z2122 109),Z5996,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3000 60),(R Z7247 u64 64),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(R Z4462 u126 126),(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u93 Z1534 93),Z5450,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2312 45),Z6533,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7522,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R Z4671 u106 106),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1825,Z5587,Z1825,Z1825⟩,⟨(R u49 Z2532 49),Z6756,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3620,Z7725,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,Z7748,(R u65 Z25 65)⟩,⟨(R u29 Z1051 29),(R Z4731 u126 126),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1848,(R Z5633 u106 106),Z1848,Z1848⟩,⟨(R u49 Z2591 49),Z6809,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3885,(R Z7842 u64 64),(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),Z4859,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2022 103),(R Z5769 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2852,Z6983,Z2852,Z2852⟩⟩,⟨⟨(R Z401 u80 80),Z4170,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u60 Z1426 60),(R Z5141 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2217,Z6180,Z2217,Z2217⟩,⟨Z3051,Z7275,Z3051,Z3051⟩⟩,⟨⟨(R Z722 u77 77),Z4530,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u88 Z1637 88),Z5498,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2359 109),Z6608,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3373,Z7591,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,Z7770,(R u1 Z43 1)⟩,⟨Z1127,Z4800,Z1127,Z1127⟩,⟨Z1866,Z5662,Z1866,Z1866⟩,⟨(R u84 Z2664 84),Z6843,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z288,Z4006,Z288,Z288⟩,⟨Z1336,(R Z4888 u106 106),Z1336,Z1336⟩,⟨Z2050,Z5807,Z2050,Z2050⟩,⟨(R u88 Z2884 88),Z7014,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R Z506 u76 76),Z4336,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1483 29),(R Z5163 u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2244,Z6368,Z2244,Z2244⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7352 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4564 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1729,Z5526,Z1729,Z1729⟩,⟨(R (R Z2484 u80 80) u111 111),Z6668,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3506,Z7691,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3800,(R Z7790 u64 64),(R u1 Z90 1)⟩,⟨(R Z1170 u24 24),(R Z4819 u106 106),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1937,(R Z5707 u126 126),Z1937,Z1937⟩,⟨Z2749,Z6860,Z2749,Z2749⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z4032,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1359,Z5093,Z1359,Z1359⟩,⟨Z2068,(R Z5871 u126 126),Z2068,Z2068⟩,⟨(R u60 Z2958 60),Z7183,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4426,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u29 Z1504 29),(R Z5192 u126 126),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6448 u64 64),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3237,(R Z7382 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u84 Z925 84),Z4607,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u103 Z1796 103),Z5550,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2518 113),(R Z6712 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3575,Z7712,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3862,(R Z7817 u64 64),(R u65 Z130 65)⟩,⟨(R u88 Z1237 88),Z4839,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z1969,(R Z5734 u106 106),Z1969,Z1969⟩,⟨Z2796,(R Z6880 u64 64),Z2796,Z2796⟩⟩,⟨⟨Z360,Z4138,Z360,Z360⟩,⟨Z1396,Z5117,Z1396,Z1396⟩,⟨Z2150,Z6008,Z2150,Z2150⟩,⟨(R u60 Z3005 60),Z7251,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R Z4487 u106 106),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u29 Z1557 29),(R Z5457 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2322 109),Z6544,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3318,Z7531,Z3318,Z3318⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R Z4687 u126 126),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1829,Z5599,Z1829,Z1829⟩,⟨(R u113 Z2552 113),Z6761,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3639,Z7730,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3710,(R Z7753 u64 64),(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),Z4755,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1852,Z5643,Z1852,Z1852⟩,⟨(R u113 Z2605 113),Z6830,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z261,Z3980,(R Z7847 u64 64),Z261⟩,⟨Z1307,(R Z4866 u126 126),Z1307,Z1307⟩,⟨(R (R u103 Z2028 103) u111 111),Z5775,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2867,Z6987,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z441 65),Z4175,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1441 84),(R Z5146 u126 126),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2224,Z6228,Z2224,Z2224⟩,⟨(R u60 Z3060 60),Z7281,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4536,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u88 Z1650 88),Z5505,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u45 Z2385 45),(R Z6628 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3439,Z7606,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,Z7774,(R u65 Z63 65)⟩,⟨(R u88 Z1134 88),Z4804,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1870,(R Z5670 u126 126),Z1870,Z1870⟩,⟨(R Z2675 u124 124),Z6848,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z292,Z4011,Z292,Z292⟩,⟨Z1345,Z4893,Z1345,Z1345⟩,⟨(R Z2055 u39 39),(R Z5816 u126 126),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u49 Z2908 49),Z7029,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z510 u106 106),Z4351,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1488 93),(R Z5174 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 Z2250 60),Z6388,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7356,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4575,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1737,Z5532,Z1737,Z1737⟩,⟨(R u113 Z2506 113),Z6680,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3533,Z7697,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3824,Z7798,(R u1 Z101 1)⟩,⟨(R u88 Z1175 88),(R Z4824 u126 126),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1946,Z5712,Z1946,Z1946⟩,⟨Z2759,Z6864,Z2759,Z2759⟩⟩,⟨⟨(R u79 Z334 79),(R Z4042 u126 126),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1374,Z5098,Z1374,Z1374⟩,⟨Z2073,Z5960,Z2073,Z2073⟩,⟨Z2965,Z7221,Z2965,Z2965⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R Z4442 u106 106),(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u29 Z1508 29),Z5434,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2298 45),Z6508,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3261 u111 111),Z7390,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z936,(R Z4616 u126 126),Z936,Z936⟩,⟨Z1815,(R Z5567 u106 106),Z1815,Z1815⟩,⟨(R u49 Z2523 49),Z6729,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3594,(R Z7717 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3873,(R Z7822 u64 64),(R u12 Z159 12)⟩,⟨(R u88 Z1242 88),Z4844,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1974,Z5739,Z1974,Z1974⟩,⟨(R Z2810 u39 39),Z6904,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u16 Z368 16),Z4147,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1408,Z5123,Z1408,Z1408⟩,⟨Z2159,Z6024,Z2159,Z2159⟩,⟨Z3018,Z7259,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z589 12),Z4498,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u93 Z1580 93),(R Z5462 u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2329,Z6564,Z2329,Z2329⟩,⟨Z3328,Z7542,Z3328,Z3328⟩⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z4695,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1833,Z5604,Z1833,Z1833⟩,⟨(R u113 Z2556 113),Z6770,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3645,Z7734,Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31099 ok31099)
