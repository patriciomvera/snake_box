import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s22281 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144037461594194016) (lf 57349) (lf 57349)) (node (lf 57728185999369) (lf 117659958689846) (lf 57728185999369) (lf 57728185999369)) (lf 1827019) (lf 141304359002305)) (node (node (lf 1006739467) (lf 9371702681051725103134) (lf 1006739467) (lf 1006739467)) (node (lf 12148056213) (lf 139652339056726) (lf 12148056213) (lf 12148056213)) (lf 7315726437) (lf 3277107)) (node (node (lf 9731956877) (lf 7822239234749645635624) (lf 9731956877) (lf 9731956877)) (node (lf 125907840311429) (lf 9395699724) (lf 125907840311429) (lf 125907840311429)) (lf 130307900154029) (lf 3162487)) (node (node (lf 10671546511) (lf 7822230230848925761582) (lf 10671546511) (lf 10671546511)) (node (lf 1663119) (lf 936839987327336486) (lf 1663119) (lf 1663119)) (lf 69826975260727) (lf 11544059948))) (node (node (node (lf 1335435) (lf 7084324422609508073488) (lf 1335435) (lf 1335435)) (node (lf 3020251173) (lf 116561118134336) (lf 3020251173) (lf 3020251173)) (lf 14832804045) (lf 3227907)) (node (node (lf 95117487743115) (lf 7822230222052832739358) (lf 95117487743115) (lf 95117487743115)) (node (lf 35737953558581) (lf 5239505895649074839560) (lf 35737953558581) (lf 35737953558581)) (lf 1892455) (lf 3408193)) (node (node (lf 5704425477) (lf 8265096200508301541416) (lf 5704425477) (lf 5704425477)) (node (lf 57729796874249) (lf 114358739402766) (lf 57729796874249) (lf 57729796874249)) (lf 140203773485231) (lf 3408255)) (node (node (lf 29140078370853) (lf 9371900848231422787630) (lf 29140078370853) (lf 29140078370853)) (node (lf 15101206673) (lf 16375513144) (lf 15101206673) (lf 15101206673)) (lf 140204310421687) (lf 1008905279020367907))) (node (node (node (lf 10000375941) (lf 9371756716550672252944) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 116561655005256) (lf 7449468967) (lf 7449468967)) (lf 1826975) (lf 3457297)) (node (node (lf 25840603750411) (lf 9298023791147809767454) (lf 25840603750411) (lf 25840603750411)) (node (lf 1482925) (lf 8560036922513145774088) (lf 1482925) (lf 1482925)) (lf 13282196222757368004648) (lf 3408215)) (node (node (lf 47832447049751) (lf 6715425585324827770924) (lf 47832447049751) (lf 47832447049751)) (node (lf 1925323) (lf 738672806019235862) (lf 1925323) (lf 1925323)) (lf 68727597867061) (lf 9663963152)) (node (node (lf 1368103) (lf 7822320306140008218676) (lf 1368103) (lf 1368103)) (node (lf 12544200348022960848916) (lf 129756331606096) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 141303956300021) (lf 1144014369366499382))) (node (node (node (lf 11208351879) (lf 9150539902853831098384) (lf 11208351879) (lf 11208351879)) (node (lf 3020234769) (lf 139651667968076) (lf 3020234769) (lf 3020234769)) (lf 942183) (lf 3440927)) (node (node (lf 11745222791) (lf 9371954882630858309662) (lf 11745222791) (lf 11745222791)) (node (lf 565315) (lf 1153056753664835592) (lf 565315) (lf 565315)) (lf 1117020815994978472) (lf 3228003)) (node (node (lf 100615985488007) (lf 7527172396562072010796) (lf 100615985488007) (lf 100615985488007)) (node (lf 114912724033677) (lf 11006312484) (lf 114912724033677) (lf 114912724033677)) (lf 139104933028021) (lf 810740302842593320)) (node (node (lf 2751782949) (lf 9372062981116543303732) (lf 2751782949) (lf 2751782949)) (node (lf 1540282755446358038) (lf 1153052362329145452) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 141304224719085) (lf 13691543628)))) (node (node (node (node (lf 548871) (lf 16912449603) (lf 548871) (lf 548871)) (node (lf 128104447385737) (lf 138550679928886) (lf 128104447385737) (lf 128104447385737)) (lf 6510321749) (lf 141304224751841)) (node (node (lf 9597722763) (lf 7822194193255813709854) (lf 9597722763) (lf 9597722763)) (node (lf 31339772698647) (lf 9298276029010826690656) (lf 31339772698647) (lf 31339772698647)) (lf 7852564517) (lf 3522869)) (node (node (lf 14026940553) (lf 7527136365566029725736) (lf 14026940553) (lf 14026940553)) (node (lf 1026937276696404100) (lf 114358605185036) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 139104127393965) (lf 3424633)) (node (node (lf 1843359) (lf 7379562416274619760686) (lf 1843359) (lf 1843359)) (node (lf 1958031) (lf 114360350015526) (lf 1958031) (lf 1958031)) (lf 113039213253971786519593014) (lf 819750800632234030))) (node (node (node (lf 872488965) (lf 9297933711458680799248) (lf 872488965) (lf 872488965)) (node (lf 3020201997) (lf 8265105220901695832128) (lf 3020201997) (lf 3020201997)) (lf 8523620447) (lf 3416479)) (node (node (lf 112709673787525) (lf 9297969747952281223198) (lf 112709673787525) (lf 112709673787525)) (node (lf 66524816023607) (lf 7674476113383164837896) (lf 66524816023607) (lf 66524816023607)) (lf 7449927719) (lf 3547567)) (node (node (lf 14295408787) (lf 8265105207707556298792) (lf 14295408787) (lf 14295408787)) (node (lf 14027399365) (lf 1153051256509267982) (lf 14027399365) (lf 14027399365)) (lf 16040911023) (lf 756694357259911184)) (node (node (lf 88255274378863047984037892) (lf 138550143057966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728595) (lf 140753863868472) (lf 1728595) (lf 1728595)) (lf 140204310192311) (lf 864791194952532022))) (node (node (node (lf 13221666949) (lf 9371765723749927010320) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 123158724870216) (lf 131403384938639) (lf 131403384938639)) (lf 193520556818524) (lf 3162391)) (node (node (lf 9961448981879765196806) (lf 9298059819944828796958) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 4362592311) (lf 1062924286098341896) (lf 4362592311) (lf 4362592311)) (lf 13282196222757233557544) (lf 3359067)) (node (node (lf 10671546515) (lf 98967589650476) (lf 10671546515) (lf 10671546515)) (node (lf 44535388921869) (lf 9076536757075279380502) (lf 44535388921869) (lf 44535388921869)) (lf 68727329169461) (lf 1134986279256612880)) (node (node (lf 88859811120682653817520134) (lf 9371846808334429126708) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117112149942421) (lf 17181573200) (lf 117112149942421) (lf 117112149942421)) (lf 1153058410315284712) (lf 963875884313002048))) (node (node (node (lf 1368199) (lf 123154966773776) (lf 1368199) (lf 1368199)) (node (lf 3691421747) (lf 9298167936022699835476) (lf 3691421747) (lf 3691421747)) (lf 1892581) (lf 3178789)) (node (node (lf 9346855575561) (lf 9298275992726942973982) (lf 9346855575561) (lf 9346855575561)) (node (lf 46734412161093) (lf 7674512144379207122956) (lf 46734412161093) (lf 46734412161093)) (lf 16040960235) (lf 3178857)) (node (node (lf 1237129) (lf 9371900847131911159852) (lf 1237129) (lf 1237129)) (node (lf 8707854109071898132676) (lf 107763145932836) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104664461525) (lf 864783491727163427)) (node (node (lf 2751782921) (lf 7822284278442500816950) (lf 2751782921) (lf 2751782921)) (node (lf 14430134423) (lf 1153056760912593012) (lf 14430134423) (lf 14430134423)) (lf 14093884496544902529086) (lf 14228414548)))) (node (node (node (node (lf 1106053) (lf 6641539514444890226704) (lf 1106053) (lf 1106053)) (node (lf 1044928033423917192) (lf 7822320312737077985344) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 8389369941) (lf 1157564759124410560)) (node (node (lf 1155085) (lf 9297933719155262193694) (lf 1155085) (lf 1155085)) (node (lf 93694038668630720082395158) (lf 9127813128) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15638241477) (lf 3211577)) (node (node (lf 3422740499) (lf 105564391079976) (lf 3422740499) (lf 3422740499)) (node (lf 1646727) (lf 17181016076) (lf 1646727) (lf 1646727)) (lf 1135037413930401964) (lf 3375485)) (node (node (lf 123158188507280) (lf 9150449847353957941294) (lf 123158188507280) (lf 123158188507280)) (node (lf 44535388905489) (lf 1153051258119880742) (lf 44535388905489) (lf 44535388905489)) (lf 136905775538359) (lf 11678277678))) (node (node (node (lf 4630618117) (lf 9150368766067990708240) (lf 4630618117) (lf 4630618117)) (node (lf 15906218149) (lf 9150593972437638709312) (lf 15906218149) (lf 15906218149)) (lf 8523603999) (lf 3383707)) (node (node (lf 918813498284261508) (lf 100066161770526) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 66524816023593) (lf 6125057697579801018376) (lf 66524816023593) (lf 66524816023593)) (lf 1908967) (lf 3457353)) (node (node (lf 14295670933) (lf 136350717116456) (lf 14295670933) (lf 14295670933)) (node (lf 15638012041) (lf 8560027921910960783380) (lf 15638012041) (lf 15638012041)) (lf 16577896691) (lf 819744752043212816)) (node (node (lf 125905692598437) (lf 8264961099116549947444) (lf 125905692598437) (lf 125905692598437)) (node (lf 14295916691) (lf 127556503011396) (lf 14295916691) (lf 14295916691)) (lf 9150697582724241866934) (lf 954863182198366262))) (node (node (node (lf 1543577607) (lf 9150449830861283524624) (lf 1543577607) (lf 1543577607)) (node (lf 130853629116558) (lf 9372081006510169096264) (lf 130853629116558) (lf 130853629116558)) (lf 17248821471) (lf 3375389)) (node (node (lf 9731956871) (lf 116558836432926) (lf 9731956871) (lf 9731956871)) (node (lf 4228309023) (lf 8560226073697495678984) (lf 4228309023) (lf 4228309023)) (lf 136904835899593) (lf 3318163)) (node (node (lf 12282224791) (lf 100067101294636) (lf 12282224791) (lf 12282224791)) (node (lf 44535388872717) (lf 9076734915458884042774) (lf 44535388872717) (lf 44535388872717)) (lf 112434676543674628493180980) (lf 819744752982736926)) (node (node (lf 100616656707719) (lf 8265105214304626065460) (lf 100616656707719) (lf 100616656707719)) (node (lf 990909030104334484) (lf 17181769832) (lf 990909030104334484) (lf 990909030104334484)) (lf 140754200477928) (lf 12885450816))) (node (node (node (lf 11342520455) (lf 9298275985030361579536) (lf 11342520455) (lf 11342520455)) (node (lf 64325255864371) (lf 9298276022413756923988) (lf 64325255864371) (lf 64325255864371)) (lf 1925351) (lf 3211559)) (node (node (lf 44531361898505) (lf 9297933724652820332584) (lf 44531361898505) (lf 44531361898505)) (node (lf 97926681115943859833552900) (lf 6125057699778824273932) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1941613) (lf 3244399)) (node (node (lf 19059671060) (lf 123156845821996) (lf 19059671060) (lf 19059671060)) (node (lf 8707854107422429315212) (lf 127554355527716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9298276040563618382004) (lf 11275624488)) (node (node (lf 3825541157) (lf 9298023804341949300790) (lf 3825541157) (lf 3825541157)) (lf 778333) (lf 141304358953199) (lf 14362001443)))) (node (node (node (node (lf 1138823) (lf 86871082516496) (lf 1138823) (lf 1138823)) (node (lf 3020251147) (lf 112163071557696) (lf 3020251147) (lf 3020251147)) (lf 1024093) (lf 1157563659344150720)) (node (node (lf 5167521805) (lf 9297942726354516951070) (lf 5167521805) (lf 5167521805)) (node (lf 12282282134) (lf 13154345028) (lf 12282282134) (lf 12282282134)) (lf 15906676901) (lf 3506491)) (node (node (lf 1220629) (lf 109962437656616) (lf 1220629) (lf 1220629)) (node (lf 1646665) (lf 936826793187803150) (lf 1646665) (lf 1646665)) (lf 69826438291503) (lf 3506557)) (node (node (lf 417827) (lf 9298059828740921819182) (lf 417827) (lf 417827)) (node (lf 15101206733) (lf 13153894456) (lf 15101206733) (lf 15101206733)) (lf 136905775440087) (lf 864790088998453300))) (node (node (node (lf 9463472261) (lf 7822230214356251344912) (lf 9463472261) (lf 9463472261)) (node (lf 3154468903) (lf 9298276011418640646208) (lf 3154468903) (lf 3154468903)) (lf 1827031) (lf 3293449)) (node (node (lf 1171471) (lf 7822284265248361283614) (lf 1171471) (lf 1171471)) (node (lf 1414197357364789290) (lf 8707601867903835865096) (lf 1414197357364789290) (lf 1414197357364789290)) (lf 16040911015) (lf 3391829)) (node (node (lf 30238650327059) (lf 7822203208151649861676) (lf 30238650327059) (lf 30238650327059)) (node (lf 12175328511995280900106) (lf 107762072190996) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 2007157) (lf 918823943845543952)) (node (node (lf 6641602578041397330052) (lf 8265006135112823734324) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1089988771796639890) (lf 1153051260133146692) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 66528440393785) (lf 12214362166))) (node (node (node (lf 2617434119) (lf 9371846788543219826704) (lf 2617434119) (lf 2617434119)) (node (lf 4362461225) (lf 117661435084876) (lf 4362461225) (lf 4362461225)) (lf 1153045214564942032) (lf 3490077)) (node (node (lf 10671480971) (lf 117658348077086) (lf 10671480971) (lf 10671480971)) (node (lf 8523341855) (lf 134149546344456) (lf 8523341855) (lf 8523341855)) (lf 1117020816129425608) (lf 3473761)) (node (node (lf 14429905047) (lf 8265006130714777223212) (lf 14429905047) (lf 14429905047)) (node (lf 114912724082885) (lf 91270471270436) (lf 114912724082885) (lf 114912724082885)) (lf 139104664576213) (lf 10603749406)) (node (node (lf 8486285992611741450374) (lf 9298167918430513791028) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1098999269653250196) (lf 17181868148) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2072701) (lf 1144019869408149568))) (node (node (node (lf 13490069641) (lf 7895963155152276619294) (lf 13490069641) (lf 13490069641)) (node (lf 64325255864341) (lf 9298167937122211463254) (lf 64325255864341) (lf 64325255864341)) (lf 1925283) (lf 3309867)) (node (node (lf 5435957261) (lf 98967321215016) (lf 5435957261) (lf 5435957261)) (node (lf 117111478853765) (lf 1153011673955860492) (lf 117111478853765) (lf 117111478853765)) (lf 68726792233005) (lf 3482023)) (node (node (lf 1288063580368977934) (lf 136350985551916) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1827025) (lf 17181212708) (lf 1827025) (lf 1827025)) (lf 69827109511255) (lf 864785697394393132)) (node (node (lf 57728185999397) (lf 112162400469046) (lf 57728185999397) (lf 57728185999397)) (lf 1827037) (lf 140754603065566) (lf 1144031961552699459))))) (node (node (node (node (node (lf 548869) (lf 16644333688) (lf 548869) (lf 548869)) (node (lf 92919941079177) (lf 123157516910646) (lf 92919941079177) (lf 92919941079177)) (lf 1728715) (lf 141304358969569)) (node (node (lf 2885787659) (lf 6641602572536254922782) (lf 2885787659) (lf 2885787659)) (node (lf 134152566636692) (lf 136354475212896) (lf 134152566636692) (lf 134152566636692)) (lf 7047258181) (lf 3309875)) (node (node (lf 9731956873) (lf 8264961092519480180776) (lf 9731956873) (lf 9731956873)) (node (lf 1026937276964864197) (lf 1062926485121597452) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 139104127590605) (lf 3211639)) (node (node (lf 122056462221454) (lf 98967723868206) (lf 122056462221454) (lf 122056462221454)) (node (lf 16040681615) (lf 1044926379994841126) (lf 16040681615) (lf 16040681615)) (lf 69826975162455) (lf 11543273516))) (node (node (node (lf 1335443) (lf 7822194185559232315408) (lf 1335443) (lf 1335443)) (node (lf 3020251149) (lf 9150539929242110165056) (lf 3020251149) (lf 3020251149)) (lf 16980353237) (lf 3260675)) (node (node (lf 112709673787531) (lf 8264952079822667284510) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339772813353) (lf 5534653800828964536328) (lf 31339772813353) (lf 31339772813353)) (lf 7449944167) (lf 3440961)) (node (node (lf 5704687637) (lf 116559507521576) (lf 5704687637) (lf 5704687637)) (node (lf 1477224663142137864) (lf 8560226076996030562318) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 16040943791) (lf 3441023)) (node (node (lf 29140078338053) (lf 117659421818926) (lf 29140078338053) (lf 29140078338053)) (node (lf 123709085556937) (lf 16509747256) (lf 123709085556937) (lf 123709085556937)) (lf 135805995245751) (lf 12080021539))) (node (node (node (lf 11074117765) (lf 7084369458605781860368) (lf 11074117765) (lf 11074117765)) (node (lf 7449468943) (lf 9298113886230101524552) (lf 7449468943) (lf 7449468943)) (lf 17114587295) (lf 3195157)) (node (node (lf 25840603750407) (lf 9371810767442782191646) (lf 25840603750407) (lf 25840603750407)) (node (lf 2072757) (lf 8707610875103090622472) (lf 2072757) (lf 2072757)) (lf 13282128667113555558440) (lf 3424599)) (node (node (lf 10256777044239291965458) (lf 7084360466799689891884) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1663115) (lf 7231862349700968775702) (lf 1663115) (lf 1663115)) (lf 66528305913909) (lf 10939924496)) (node (node (lf 88858040197222780681601030) (lf 109963242962996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12544308438262509879316) (lf 130855843250256) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 136905775554793) (lf 918839882200670272))) (node (node (node (lf 1171591) (lf 9298113855443775946768) (lf 1171591) (lf 1171591)) (node (lf 4362444817) (lf 117661971955796) (lf 4362444817) (lf 4362444817)) (lf 843843) (lf 3473695)) (node (node (lf 11745353871) (lf 136350046027806) (lf 11745353871) (lf 11745353871)) (node (lf 614467) (lf 6051171644292049518604) (lf 614467) (lf 614467)) (lf 7449976939) (lf 3260771)) (node (node (lf 118209782210711) (lf 109962706092076) (lf 118209782210711) (lf 118209782210711)) (node (lf 130306960629957) (lf 1044925280483213348) (lf 130306960629957) (lf 130306960629957)) (lf 136905641205973) (lf 810740296400142376)) (node (node (lf 31338833174565) (lf 9372080995515052818484) (lf 31338833174565) (lf 31338833174565)) (node (lf 12618104422856248672278) (lf 1153055660864077932) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17249050861) (lf 13690830915)))) (node (node (node (node (lf 155659) (lf 17046683683) (lf 155659) (lf 155659)) (node (lf 92919873962120) (lf 139650191573046) (lf 92919873962120) (lf 92919873962120)) (lf 6510321741) (lf 141304224751809)) (node (node (lf 13624254603) (lf 8264916051025648255006) (lf 13624254603) (lf 13624254603)) (node (lf 65424767508519) (lf 138555109113976) (lf 65424767508519) (lf 65424767508519)) (lf 6778560549) (lf 3359031)) (node (node (lf 936828446616682632) (lf 7822284270745919422504) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1026937276964839556) (lf 8707800028486463782924) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1135037413930598604) (lf 3449251)) (node (node (lf 1581201) (lf 7822284274044454305838) (lf 1581201) (lf 1581201)) (node (lf 1071978771065159822) (lf 1153035864956862502) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 113038991888536552793096246) (lf 864786796906020910))) (node (node (node (lf 2483101701) (lf 9371720687753653223440) (lf 2483101701) (lf 2483101701)) (node (lf 7315234853) (lf 117660629778496) (lf 7315234853) (lf 7315234853)) (lf 6510338079) (lf 3449251)) (node (node (lf 112711552868493) (lf 9371756724247253647390) (lf 112711552868493) (lf 112711552868493)) (node (lf 66524279136297) (lf 1152998479547695112) (lf 66524279136297) (lf 66524279136297)) (lf 7986798631) (lf 3195205)) (node (node (lf 117110136283283) (lf 117659019165736) (lf 117110136283283) (lf 117110136283283)) (node (lf 15638012101) (lf 1153052356020912142) (lf 15638012101) (lf 15638012101)) (lf 17114718383) (lf 774708755769425936)) (node (node (lf 88255274414891845003001860) (lf 139649654702126) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5839167571) (lf 140753998102584) (lf 5839167571) (lf 5839167571)) (lf 135805189939383) (lf 864791188510081078))) (node (node (node (lf 13221798021) (lf 7527136352371890192400) (lf 13221798021) (lf 13221798021)) (node (lf 11745411214) (lf 136352864600136) (lf 11745411214) (lf 11745411214)) (lf 1585320401457348688) (lf 3211543)) (node (node (lf 96216999387275) (lf 7896125284738862252062) (lf 96216999387275) (lf 96216999387275)) (node (lf 4362592303) (lf 107761266884616) (lf 4362592303) (lf 4362592303)) (lf 136904835915977) (lf 3391835)) (node (node (lf 12282159251) (lf 9371756731943835041836) (lf 12282159251) (lf 12282159251)) (node (lf 42336231399437) (lf 936831191234314262) (lf 42336231399437) (lf 42336231399437)) (lf 112434676557187077582389332) (lf 1143993478645571600)) (node (node (lf 100617059377319) (lf 112162266251316) (lf 100617059377319) (lf 100617059377319)) (node (lf 134705007206597) (lf 1153055658985029712) (lf 134705007206597) (lf 134705007206597)) (lf 1153058410315284712) (lf 963875879145463872))) (node (node (node (lf 40134926016521) (lf 136349106503696) (lf 40134926016521) (lf 40134926016521)) (node (lf 92487031301390908245950482) (lf 136353669906516) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1925349) (lf 3195173)) (node (node (lf 1140973581) (lf 9372080983420424912926) (lf 1140973581) (lf 1140973581)) (node (lf 42336097181701) (lf 8707529812508821061644) (lf 42336097181701) (lf 42336097181701)) (lf 15906726091) (lf 3211625)) (node (node (lf 1220745) (lf 8265105209906579554348) (lf 1220745) (lf 1220745)) (node (lf 8117504253868195217548) (lf 8560172045895129923620) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104664330421) (lf 864783498371137576)) (node (node (lf 7046766631) (lf 8265006136212335362102) (lf 7046766631) (lf 7046766631)) (lf 16577716439) (lf 14093884496544902398014) (lf 14227767363)))) (node (node (node (node (lf 1138821) (lf 7084261372214724771856) (lf 1138821) (lf 1138821)) (node (lf 127554691580040) (lf 109964048269376) (lf 127554691580040) (lf 127554691580040)) (lf 761941) (lf 9482770506747171569856)) (node (node (lf 1140957195) (lf 9371720695450234617886) (lf 1140957195) (lf 1140957195)) (node (lf 93696104730989123407855654) (lf 1044909888595886088) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15638241445) (lf 3277113)) (node (node (lf 14161191059) (lf 9150449844055423057960) (lf 14161191059) (lf 14161191059)) (node (lf 1892567) (lf 1153003977508569102) (lf 1892567) (lf 1892567)) (lf 1135037413527748780) (lf 3391869)) (node (node (lf 303139) (lf 9298023799943902789678) (lf 303139) (lf 303139)) (node (lf 53331750395921) (lf 1153052357631524902) (lf 53331750395921) (lf 53331750395921)) (lf 140204444672231) (lf 11677491246))) (node (node (node (lf 2483200005) (lf 9371729694952907980816) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 136352327729216) (lf 130303739076749) (lf 130303739076749)) (lf 15101321431) (lf 3178761)) (node (node (lf 918828891648401546) (lf 9297978755151535980574) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11511308765289750364200) (lf 738665109437841416) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 15638257831) (lf 3244363)) (node (node (lf 117110136283269) (lf 138549740404776) (lf 117110136283269) (lf 117110136283269)) (node (lf 128107132035269) (lf 882786895388934164) (lf 128107132035269) (lf 128107132035269)) (lf 16443662547) (lf 819734301515366416)) (node (node (lf 99517145063557) (lf 100067638165556) (lf 99517145063557) (lf 99517145063557)) (node (lf 16309215443) (lf 129755526299716) (lf 16309215443) (lf 16309215443)) (lf 9372063017957162926262) (lf 963870386754863158))) (node (node (node (lf 2617319431) (lf 9298023783451228373008) (lf 2617319431) (lf 2617319431)) (node (lf 130853629116558) (lf 116561923440716) (lf 130853629116558) (lf 130853629116558)) (lf 15101305041) (lf 3391773)) (node (node (lf 96217938927759) (lf 9150539910550412492830) (lf 96217938927759) (lf 96217938927759)) (node (lf 8523341879) (lf 8707800026287440527368) (lf 8523341879) (lf 8523341879)) (lf 136904835899561) (lf 3375457)) (node (node (lf 14429708439) (lf 9297978762848117375020) (lf 14429708439) (lf 14429708439)) (node (lf 59928820162573) (lf 17181098006) (lf 59928820162573) (lf 59928820162573)) (lf 139104933028083) (lf 864780749256523806)) (node (node (lf 127005875314855) (lf 117659824472116) (lf 127005875314855) (lf 127005875314855)) (node (lf 1098999269653364884) (lf 17181802604) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140754200461544) (lf 1116998268757762112))) (node (node (node (lf 9731907717) (lf 9372080975723843518480) (lf 9731907717) (lf 9731907717)) (node (lf 64324987412501) (lf 9372081013107238862932) (lf 64324987412501) (lf 64324987412501)) (lf 1990887) (lf 3227943)) (node (node (lf 5435957263) (lf 95668786282536) (lf 5435957263) (lf 5435957263)) (node (lf 117111747322053) (lf 738667308461096972) (lf 117111747322053) (lf 117111747322053)) (lf 68726792478797) (lf 3285391)) (node (node (lf 19059671052) (lf 9150593961442522431532) (lf 19059671052) (lf 19059671052)) (node (lf 8707854109071898083468) (lf 130852890460196) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9298262528114529304756) (lf 1116985074618228776)) (node (node (lf 2751766537) (lf 9371810780636921724982) (lf 2751766537) (lf 2751766537)) (lf 761939) (lf 1153061708850118878) (lf 14362001475)))) (node (node (node (node (lf 1204359) (lf 9150296708473952649232) (lf 1204359) (lf 1204359)) (node (lf 7181017131) (lf 9150503900445091135552) (lf 7181017131) (lf 7181017131)) (lf 15101305045) (lf 3162371)) (node (node (lf 3020005381) (lf 9371729702649489375262) (lf 3020005381) (lf 3020005381)) (node (lf 16510279846) (lf 13959651408) (lf 16510279846) (lf 16510279846)) (lf 16443547845) (lf 3522875)) (node (node (lf 3556941843) (lf 9298059825442386935848) (lf 3556941843) (lf 3556941843)) (node (lf 57729796874309) (lf 9529917454) (lf 57729796874309) (lf 57729796874309)) (lf 1648378493627318318) (lf 3539325)) (node (node (lf 1351843) (lf 112161863598126) (lf 1351843) (lf 1351843)) (node (lf 14027432081) (lf 140750642249784) (lf 14027432081) (lf 14027432081)) (lf 136905775440055) (lf 900818886352986164))) (node (node (node (lf 10000343173) (lf 98965710602256) (lf 10000343173) (lf 10000343173)) (node (lf 3154468879) (lf 9372081002112122585152) (lf 3154468879) (lf 3154468879)) (lf 17114587351) (lf 3178765)) (node (node (lf 17043571204107) (lf 8265006123018195828766) (lf 17043571204107) (lf 17043571204107)) (node (lf 1581237) (lf 747672308692598792) (lf 1581237) (lf 1581237)) (lf 2023655) (lf 3424597)) (node (node (lf 47830836371475) (lf 95669054717996) (lf 47830836371475) (lf 47830836371475)) (node (lf 1679563) (lf 114359142055956) (lf 1679563) (lf 1679563)) (lf 68727329415253) (lf 954852740864573456)) (node (node (lf 8412490009117514285188) (lf 105565196386356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1744981) (lf 1153052359644790852) (lf 1744981) (lf 1744981)) (lf 66528440295481) (lf 1116992771199623222))) (node (node (node (lf 9597689991) (lf 112159850332176) (lf 9597689991) (lf 9597689991)) (node (lf 3154452497) (lf 123158993305676) (lf 3154452497) (lf 3154452497)) (lf 843877) (lf 3522845)) (node (node (lf 11745222795) (lf 9150548917749667250206) (lf 11745222795) (lf 11745222795)) (node (lf 1581121) (lf 17180983304) (lf 1581121) (lf 1581121)) (lf 1117020816129425576) (lf 3490145)) (node (node (lf 100615985488019) (lf 105564659515436) (lf 100615985488019) (lf 100615985488019)) (node (lf 130305886871749) (lf 8560036937906308562980) (lf 130305886871749) (lf 130305886871749)) (lf 134706483601589) (lf 1144003926154002462)) (node (node (lf 8486322021408760414342) (lf 136351522422836) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1761367) (lf 17181884534) (lf 1761367) (lf 1761367)) (lf 1711436586065756252) (lf 13423108168))) (node (node (node (lf 13490266249) (lf 92369580261406) (lf 13490266249) (lf 13490266249)) (node (lf 64324987297813) (lf 9371954913417183887446) (lf 64324987297813) (lf 64324987297813)) (lf 1990819) (lf 3326251)) (node (node (lf 5435957257) (lf 9297969753449839362088) (lf 5435957257) (lf 5435957257)) (node (lf 125907571875973) (lf 7674593209172499939340) (lf 125907571875973) (lf 125907571875973)) (lf 13429720636300764741676) (lf 3195253)) (node (node (lf 1288081172555022350) (lf 138550008840236) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1958097) (lf 9003056033251550101540) (lf 1958097) (lf 1958097)) (lf 69827109511223) (lf 954857684640038947)) (node (node (lf 3825541129) (lf 9371864823832450269238) (lf 3825541129) (lf 3825541129)) (lf 1810643) (lf 140204243271902) (lf 15033172003))))) (node (node (node (node (node (lf 90119) (lf 16643981379) (lf 90119) (lf 90119)) (node (lf 128104447402149) (lf 9150593966940080570422) (lf 128104447402149) (lf 128104447402149)) (lf 122060556353738) (lf 141304358969537)) (node (node (lf 2885804043) (lf 7084324430306089467934) (lf 2885804043) (lf 2885804043)) (node (lf 1499191) (lf 138553498501216) (lf 1499191) (lf 1499191)) (lf 7852630117) (lf 3391797)) (node (node (lf 9731940489) (lf 100066832859176) (lf 9731940489) (lf 9731940489)) (node (lf 954875284611965060) (lf 7674728317161321299980) (lf 954875284611965060) (lf 954875284611965060)) (lf 139104127590573) (lf 3252619)) (node (node (lf 1302673) (lf 7084369475098456277038) (lf 1302673) (lf 1302673)) (node (lf 1958111) (lf 1062940778772758566) (lf 1958111) (lf 1958111)) (lf 69826975162423) (lf 1135001672419213347))) (node (node (node (lf 729663413244969092) (lf 94567664025616) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 7315234859) (lf 9298113881832055013440) (lf 7315234859) (lf 7315234859)) (lf 16980353229) (lf 3293443)) (node (node (lf 112711552835723) (lf 98966650126366) (lf 112711552835723) (lf 112711552835723)) (node (lf 66524279136309) (lf 6124949611188743929864) (lf 66524279136309) (lf 66524279136309)) (lf 7047274535) (lf 3506497)) (node (node (lf 10182981059645083369476) (lf 9298113868637915480104) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1477237857281671176) (lf 127552879132686) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 17114718439) (lf 3506559)) (node (node (lf 55528894341157) (lf 123156980039726) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724066449) (lf 2097208) (lf 114912724066449) (lf 114912724066449)) (lf 140204310323415) (lf 12080930868))) (node (node (node (lf 13221601413) (lf 7822239221555506102288) (lf 13221601413) (lf 13221601413)) (node (lf 25841409253391) (lf 9371900862525073948744) (lf 25841409253391) (lf 25841409253391)) (lf 1843297) (lf 3277077)) (node (node (lf 9961448974183116652550) (lf 7822320294045380313118) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 2072749) (lf 936823494652919816) (lf 2072749) (lf 2072749)) (lf 108807751456828358694338600) (lf 3490135)) (node (node (lf 10256777044238822162438) (lf 7822230229749414133804) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 15772246155) (lf 90170020102166) (lf 15772246155) (lf 15772246155)) (lf 68727329300565) (lf 9664225296)) (node (node (lf 88859811120685952419553314) (lf 9150485879449511854132) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 102762974726246480931749908) (lf 134154378182736) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 141303956300009) (lf 954868685058244672))) (node (node (node (lf 11208417415) (lf 9371900831738748370960) (lf 11208417415) (lf 11208417415)) (node (lf 4362412049) (lf 123159530176596) (lf 4362412049) (lf 4362412049)) (lf 942147) (lf 3490079)) (node (node (lf 6420178585566483398790) (lf 138549069316126) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 680003) (lf 7674485122781442850828) (lf 680003) (lf 680003)) (lf 7315742763) (lf 3309923)) (node (node (lf 7896026205551422750854) (lf 112161729380396) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 121509793800333) (lf 1062939679261130788) (lf 121509793800333) (lf 121509793800333)) (lf 136905641205941) (lf 819747502097350696)) (node (node (lf 22542605918217) (lf 7379562420672666271798) (lf 22542605918217) (lf 22542605918217)) (node (lf 12618104422856248672278) (lf 1153055660998295662) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1153060609204256988) (lf 963886874261880899)))) (node (node (node (node (lf 548883) (lf 17046683715) (lf 548883) (lf 548883)) (node (lf 127554691580068) (lf 9372080996614564446262) (lf 127554691580068) (lf 127554691580068)) (lf 8389402717) (lf 141304224555201)) (node (node (lf 13624270987) (lf 94568603549726) (lf 13624270987) (lf 13624270987)) (node (lf 65424767508503) (lf 139654620758136) (lf 65424767508503) (lf 65424767508503)) (lf 15906709733) (lf 3424567)) (node (node (lf 1543675923) (lf 7896071247040891846696) (lf 1543675923) (lf 1543675923)) (node (lf 1761481) (lf 1153035863212032012) (lf 1761481) (lf 1761481)) (lf 1135037413930598572) (lf 3187075)) (node (node (lf 1843345) (lf 7896071250339426730030) (lf 1843345) (lf 1843345)) (node (lf 1712209) (lf 127554489745446) (lf 1712209) (lf 1712209)) (lf 140204444672243) (lf 900815587817930787))) (node (node (node (lf 4630585349) (lf 7822203192758487072784) (lf 4630585349) (lf 4630585349)) (node (lf 7315234829) (lf 9298122889031309770816) (lf 7315234829) (lf 7315234829)) (lf 8523604055) (lf 3514795)) (node (node (lf 112711552835717) (lf 7896026205547059920926) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737953542185) (lf 7674485120582419595272) (lf 35737953542185) (lf 35737953542185)) (lf 16040927463) (lf 3260741)) (node (node (lf 12147925125) (lf 123156577386536) (lf 12147925125) (lf 12147925125)) (node (lf 13490495625) (lf 1153056754067488782) (lf 13490495625) (lf 13490495625)) (lf 1144045712696983726) (lf 810737552788455440)) (node (node (lf 99517413531813) (lf 9372080992216517935150) (lf 99517413531813) (lf 99517413531813)) (node (lf 14430150867) (lf 114362363281476) (lf 14430150867) (lf 14430150867)) (lf 9372063017957968363734) (lf 918834384642531382))) (node (node (node (lf 7231862348606289805445) (lf 7822284257551779889168) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15973343398) (lf 138551887888456) (lf 15973343398) (lf 15973343398)) (lf 193520556818512) (lf 3277079)) (node (node (lf 9731956875) (lf 112160789856286) (lf 9731956875) (lf 9731956875)) (node (lf 4362592287) (lf 1153029265873731592) (lf 4362592287) (lf 4362592287)) (lf 136904835915945) (lf 3473755)) (node (node (lf 14429642899) (lf 7822239236948668891180) (lf 14429642899) (lf 14429642899)) (node (lf 59928551710733) (lf 7674728322658879438870) (lf 59928551710733) (lf 59928551710733)) (lf 112434676557187077582389300) (lf 756694358199435294)) (node (node (lf 96218610196615) (lf 8265096207105371308084) (lf 96218610196615) (lf 96218610196615)) (node (lf 121510330671253) (lf 134155988795496) (lf 121510330671253) (lf 121510330671253)) (lf 140754200477940) (lf 12885426211))) (node (node (node (lf 9740061023700435124228) (lf 138548129792016) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1482805) (lf 138552693194836) (lf 1482805) (lf 1482805)) (lf 1990885) (lf 3309861)) (node (node (lf 44531361898509) (lf 8264916056523206393896) (lf 44531361898509) (lf 44531361898509)) (node (lf 46734143692805) (lf 7674521151578461880332) (lf 46734143692805) (lf 46734143692805)) (lf 16040943819) (lf 3244397)) (node (node (lf 10067542152) (lf 117659287601196) (lf 10067542152) (lf 10067542152)) (node (lf 8707800064226900869260) (lf 1153029267752779812) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 134705544077493) (lf 864783491928686632)) (node (node (lf 31338833174537) (lf 105565330604086) (lf 31338833174537) (lf 31338833174537)) (lf 16577650839) (lf 14093884496544365527102) (lf 1117009263874179139)))) (node (node (node (node (lf 1204357) (lf 7526983229984559317008) (lf 1204357) (lf 1204357)) (node (lf 127554691563656) (lf 9150485886046581620800) (lf 127554691563656) (lf 127554691563656)) (lf 8389369933) (lf 1157564759124213952)) (node (node (lf 3020005387) (lf 8264925058224903012382) (lf 3020005387) (lf 3020005387)) (node (lf 93696104730989123407855638) (lf 1098953084124430344) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16443613413) (lf 3359035)) (node (node (lf 14161207443) (lf 9298023796645367906344) (lf 14161207443) (lf 14161207443)) (node (lf 1761415) (lf 90169483231246) (lf 1761415) (lf 1761415)) (lf 1957999) (lf 3416479)) (node (node (lf 319523) (lf 9371810776238875213870) (lf 319523) (lf 319523)) (node (lf 53331750363153) (lf 1153055656166457382) (lf 53331750363153) (lf 53331750363153)) (lf 140204444672215) (lf 819754099167117364))) (node (node (node (lf 4630683653) (lf 6715425569931664982032) (lf 4630683653) (lf 4630683653)) (node (lf 129753983254668) (lf 138551351017536) (lf 129753983254668) (lf 129753983254668)) (lf 1843423) (lf 3211529)) (node (node (lf 918828891447050372) (lf 9371765731446508404766) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11511308769138242388008) (lf 90169080578056) (lf 11511308769138242388008) (lf 11511308769138242388008)) (lf 16577847527) (lf 3293515)) (node (node (lf 954862087049461892) (lf 139649252048936) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 128107132035209) (lf 936830091722686484) (lf 128107132035209) (lf 128107132035209)) (lf 16577880275) (lf 864780748316999696)) (node (node (lf 125906229469349) (lf 7379562419573154644020) (lf 125906229469349) (lf 125906229469349)) (node (lf 14430134419) (lf 134153572876356) (lf 14430134419) (lf 14430134419)) (lf 2039929) (lf 12214255651))) (node (node (node (lf 1543626759) (lf 9371810759746200797200) (lf 1543626759) (lf 1543626759)) (node (lf 4362461229) (lf 9150539935839179931724) (lf 4362461229) (lf 4362461229)) (lf 17248821469) (lf 3440925)) (node (node (lf 11745239183) (lf 9298113863140357341214) (lf 11745239183) (lf 11745239183)) (node (lf 4228243487) (lf 1153035862943596552) (lf 4228243487) (lf 4228243487)) (lf 128108474212521) (lf 3408225)) (node (node (lf 12282159239) (lf 7527136367765052981292) (lf 12282159239) (lf 12282159239)) (node (lf 59928551661581) (lf 1153052356557783062) (lf 59928551661581) (lf 59928551661581)) (lf 136905641320661) (lf 10603487262)) (node (node (lf 100617059360903) (lf 123157382692916) (lf 100617059360903) (lf 100617059360903)) (node (lf 1098995421161226388) (lf 17181818990) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1024123) (lf 1135012667535654947))) (node (node (node (lf 11342520453) (lf 6641584558137745408030) (lf 11342520453) (lf 11342520453)) (node (lf 31339638464533) (lf 123159664394326) (lf 31339638464533) (lf 31339638464533)) (lf 1892515) (lf 3309863)) (node (node (lf 1140957193) (lf 7084360464600666636328) (lf 1140957193) (lf 1140957193)) (node (lf 125907840344261) (lf 90169349013516) (lf 125907840344261) (lf 125907840344261)) (lf 68726792429645) (lf 3309935)) (node (node (lf 156136825323532) (lf 9298167914032467279916) (lf 156136825323532) (lf 156136825323532)) (node (lf 1712331) (lf 134151425392676) (lf 1712331) (lf 1712331)) (lf 9298276040562678857908) (lf 1134999476013858856)) (node (node (lf 7046766629) (lf 109963377180726) (lf 7046766629) (lf 7046766629)) (lf 778323) (lf 140754603131118) (lf 1117010363385823299)))) (node (node (node (node (lf 1335431) (lf 9297870661063897497616) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 9298077853035035983936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 15101305037) (lf 3195139)) (node (node (lf 5167751181) (lf 7084360459103108497438) (lf 5167751181) (lf 5167751181)) (node (lf 16510279830) (lf 16375570548) (lf 16510279830) (lf 16510279830)) (lf 15369543845) (lf 3350935)) (node (node (lf 5704425491) (lf 8265060171711282511912) (lf 5704425491) (lf 5704425491)) (node (lf 44535120437257) (lf 7674728318260832927758) (lf 44535120437257) (lf 44535120437257)) (lf 1648386740300070958) (lf 3359103)) (node (node (lf 1368227) (lf 116559910174766) (lf 1368227) (lf 1368227)) (node (lf 15101206729) (lf 13959299128) (lf 15101206729) (lf 15101206729)) (lf 136905775308983) (lf 918833285130903604))) (node (node (node (lf 11074084997) (lf 9150395787665754980368) (lf 11074084997) (lf 11074084997)) (node (lf 7449468971) (lf 112163608428616) (lf 7449468971) (lf 7449468971)) (lf 14967038111) (lf 3162383)) (node (node (lf 17043571204103) (lf 105563719991326) (lf 17043571204103) (lf 17043571204103)) (node (lf 1581229) (lf 7674593206973476683784) (lf 1581229) (lf 1581229)) (lf 16577781927) (lf 3539285)) (node (node (lf 30238650327047) (lf 9297942734051098345516) (lf 30238650327047) (lf 30238650327047)) (node (lf 15772262603) (lf 17181081620) (lf 15772262603) (lf 15772262603)) (lf 68727329415221) (lf 963859940119330832)) (node (node (lf 8412526037914533249156) (lf 9298023803242437673012) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 64327135043605) (lf 1153055658179723332) (lf 64327135043605) (lf 64327135043605)) (lf 66528306077753) (lf 1135007169977540662))) (node (node (node (lf 11208302727) (lf 9371864802941729341456) (lf 11208302727) (lf 11208302727)) (node (lf 4362461201) (lf 136353133035596) (lf 4362461201) (lf 4362461201)) (lf 827459) (lf 3359007)) (node (node (lf 96217938911367) (lf 9371909846634584522782) (lf 96217938911367) (lf 96217938911367)) (node (lf 175926223028280) (lf 1153051256106614792) (lf 175926223028280) (lf 175926223028280)) (lf 1049465172316979368) (lf 3514795)) (node (node (lf 118208171532435) (lf 9150449846254446313516) (lf 118208171532435) (lf 118208171532435)) (node (lf 121510062301381) (lf 8707610890496253411364) (lf 121510062301381) (lf 121510062301381)) (lf 139104933028069) (lf 774711505823563816)) (node (node (lf 8486322024707295297670) (lf 138550545711156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 65426781003799) (lf 1153055660595642472) (lf 65426781003799) (lf 65426781003799)) (lf 1711436586065690716) (lf 13422362691))) (node (node (node (lf 7379454313395251101828) (lf 9150341752166807830558) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11363446580124630417428) (lf 136353804124246) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1089999768121016482) (lf 3178801)) (node (node (lf 10035389073414974177288) (lf 9371756729744811786280) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 125908377247941) (lf 8707610877302113878028) (lf 125908377247941) (lf 125908377247941)) (lf 139104127639757) (lf 3277173)) (node (node (lf 1288081174635470870) (lf 139649520484396) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1712271) (lf 1153051257985663012) (lf 1712271) (lf 1712271)) (lf 66528440148023) (lf 1008900885470511148)) (node (node (lf 7046897705) (lf 116560447045686) (lf 7046897705) (lf 7046897705)) (lf 1810635) (lf 141304359002361) (lf 15033720928))))) (node (node (node (node (node (lf 155655) (lf 16912769148) (lf 155655) (lf 155655)) (node (lf 128104447402121) (lf 136351656640566) (lf 128104447402121) (lf 128104447402121)) (lf 1810525) (lf 141304358772929)) (node (node (lf 5033287691) (lf 7527046288075924013086) (lf 5033287691) (lf 5033287691)) (node (lf 31339772796951) (lf 139653010145376) (lf 31339772796951) (lf 31339772796951)) (lf 7852564549) (lf 3424565)) (node (node (lf 14026940557) (lf 9297978760649094119464) (lf 14026940557) (lf 14026940557)) (node (lf 1026932878649892996) (lf 107761535320076) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 130307497500845) (lf 3342711)) (node (node (lf 1581215) (lf 100067235512366) (lf 1581215) (lf 1581215)) (node (lf 1826959) (lf 1153029267886997542) (lf 1826959) (lf 1826959)) (lf 69826975031351) (lf 1135001675037114412))) (node (node (node (lf 1089541) (lf 9150359758868735950864) (lf 1089541) (lf 1089541)) (node (lf 59926403964941) (lf 9371900858127027437632) (lf 59926403964941) (lf 59926403964941)) (lf 6510338135) (lf 3318163)) (node (node (lf 95117487743109) (lf 9150395795362336374814) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737953558569) (lf 630578718380752904) (lf 35737953558569) (lf 35737953558569)) (lf 7986864231) (lf 3522881)) (node (node (lf 12147925139) (lf 9371900844932887904296) (lf 12147925139) (lf 12147925139)) (node (lf 1477237857751474184) (lf 17181032462) (lf 1477237857751474184) (lf 1477237857751474184)) (lf 140203773452463) (lf 3539327)) (node (node (lf 88253503491431971867082756) (lf 136351119769646) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1008921229187940496) (lf 140753058463800) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 140204310323383) (lf 1144013269854871604))) (node (node (node (lf 11074183301) (lf 100065222246416) (lf 11074183301) (lf 11074183301)) (node (lf 61026049777679) (lf 117661166649416) (lf 61026049777679) (lf 61026049777679)) (lf 1585320401457348688) (lf 3293461)) (node (node (lf 9961448981879765196810) (lf 109961766567966) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 138551351476396) (lf 1044909887320424456) (lf 138551351476396) (lf 138551351476396)) (lf 13282196222757367775272) (lf 3539287)) (node (node (lf 10256777044239291965446) (lf 7896017206044386557996) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1679437) (lf 8560027923010472411158) (lf 1679437) (lf 1679437)) (lf 68727329300533) (lf 1116971880478695440)) (node (node (lf 88859811084653856798556166) (lf 9298059832039456702516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 134704470319301) (lf 135253889826896) (lf 134704470319301) (lf 134704470319301)) (lf 141303956283625) (lf 954868679756505152))) (node (node (node (lf 1237127) (lf 117657408552976) (lf 1237127) (lf 1237127)) (node (lf 1369119578441187344) (lf 9150593983432754987092) (lf 1369119578441187344) (lf 1369119578441187344)) (lf 106994141370981130044981282) (lf 3522847)) (node (node (lf 1187857) (lf 139648580960286) (lf 1187857) (lf 1187857)) (node (lf 1613893) (lf 666609714423037964) (lf 1613893) (lf 1613893)) (lf 7449960523) (lf 3342691)) (node (node (lf 1237141) (lf 116559775957036) (lf 1237141) (lf 1237141)) (node (lf 130305886822541) (lf 140748494667812) (lf 130305886822541) (lf 130305886822541)) (lf 136905641074869) (lf 819747495654899752)) (node (node (lf 3825541159) (lf 7527136373262611120182) (lf 3825541159) (lf 3825541159)) (node (lf 16577650899) (lf 1153056760509939822) (lf 16577650899) (lf 16577650899)) (lf 2089087) (lf 14227767331)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144050653250650179) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044928033423917192) (lf 7527172407557188288576) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 794717) (lf 141303956119745)) (node (node (lf 111060205011083) (lf 9150359766565317345310) (lf 111060205011083) (lf 111060205011083)) (node (lf 65424633258007) (lf 139654889193596) (lf 65424633258007) (lf 65424633258007)) (lf 16443580645) (lf 3178809)) (node (node (lf 3422724115) (lf 8265006128515753967656) (lf 3422724115) (lf 3422724115)) (node (lf 1892553) (lf 129751768203276) (lf 1892553) (lf 1892553)) (lf 1067481769849749676) (lf 3219847)) (node (node (lf 1843393) (lf 105564793733166) (lf 1843393) (lf 1843393)) (node (lf 53331750395977) (lf 17181229094) (lf 53331750395977) (lf 53331750395977)) (lf 136905775538391) (lf 11677319203))) (node (node (node (lf 1409392645) (lf 95667175669776) (lf 1409392645) (lf 1409392645)) (node (lf 11611185293) (lf 123158187999296) (lf 11611185293) (lf 11611185293)) (lf 6376054815) (lf 3547567)) (node (node (lf 774698310208405636) (lf 8264961087021922041886) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 66524816023605) (lf 78074452492296) (lf 66524816023605) (lf 66524816023605)) (lf 16577798375) (lf 3293509)) (node (node (lf 14295408773) (lf 9298167911833444024360) (lf 14295408773) (lf 14295408773)) (node (lf 15638077641) (lf 738671706507608084) (lf 15638077641) (lf 15638077641)) (lf 7986913395) (lf 810727102260609040)) (node (node (lf 95119098552453) (lf 7379517383576880857140) (lf 95119098552453) (lf 95119098552453)) (node (lf 16309199059) (lf 8707800059272789360708) (lf 16309199059) (lf 16309199059)) (lf 9372063017957968232630) (lf 954863187500105782))) (node (node (node (lf 1006706695) (lf 105562780467216) (lf 1006706695) (lf 1006706695)) (node (lf 15973343374) (lf 139651399532616) (lf 15973343374) (lf 15973343374)) (lf 193520556802128) (lf 3293463)) (node (node (lf 96216999387271) (lf 9150503881753393463326) (lf 96216999387271) (lf 96216999387271)) (node (lf 8523358271) (lf 114358336749576) (lf 8523358271) (lf 8523358271)) (lf 128108608430249) (lf 3539291)) (node (node (lf 10671546503) (lf 8264961094718503436332) (lf 10671546503) (lf 10671546503)) (node (lf 59928820162629) (lf 114359276273686) (lf 59928820162629) (lf 59928820162629)) (lf 112434528969722038816768052) (lf 774708756708950046)) (node (node (lf 127005338443943) (lf 116560312827956) (lf 127005338443943) (lf 127005338443943)) (node (lf 1098999269653364932) (lf 135255500439656) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 136905708437736) (lf 12886237248))) (node (node (node (lf 9731907719) (lf 139647641436176) (lf 9731907719) (lf 9731907719)) (node (lf 31339638579221) (lf 139652204838996) (lf 31339638579221) (lf 31339638579221)) (lf 1876131) (lf 3162407)) (node (node (lf 1140973577) (lf 94569274638376) (lf 1140973577) (lf 1140973577)) (node (lf 97926681079912863791333380) (lf 8707538819708075819020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 130857723322570) (lf 3162479)) (node (node (lf 19059081228) (lf 9298122878036193493036) (lf 19059081228) (lf 19059081228)) (node (lf 8707854109071898132620) (lf 114360215797796) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9298276040563618513108) (lf 1008898686447255592)) (node (node (lf 57728185999399) (lf 9150449851752004452406) (lf 57728185999399) (lf 57728185999399)) (lf 1108007568553951382) (lf 115457101795695841518534718) (lf 1144030862041055299)))) (node (node (node (node (lf 1335429) (lf 7822131135164449013776) (lf 1335429) (lf 1335429)) (node (lf 3154485291) (lf 7822338327135587500096) (lf 3154485291) (lf 3154485291)) (lf 761933) (lf 1157564758855778496)) (node (node (lf 3020038157) (lf 95668115193886) (lf 3020038157) (lf 3020038157)) (node (lf 135801968320663) (lf 11006861348) (lf 135801968320663) (lf 135801968320663)) (lf 15906676933) (lf 3391803)) (node (node (lf 115458788458643) (lf 9371810772940340330536) (lf 115458788458643) (lf 115458788458643)) (node (lf 126458200129670) (lf 1153012773601722382) (lf 126458200129670) (lf 126458200129670)) (lf 69826438324271) (lf 3441021)) (node (node (lf 352291) (lf 109962840309806) (lf 352291) (lf 352291)) (node (lf 14027432137) (lf 936856480001851448) (lf 14027432137) (lf 14027432137)) (lf 140204444672183) (lf 819754092724666420))) (node (node (node (lf 4630814725) (lf 7084360451406527102992) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 139650862661696) (lf 1433647) (lf 1433647)) (lf 17114603743) (lf 3260681)) (node (node (lf 918828891648401540) (lf 7527136360068471586846) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1007679) (lf 8560027915313891016712) (lf 1007679) (lf 1007679)) (lf 1958119) (lf 3457357)) (node (node (lf 1237015) (lf 9372080988917983051816) (lf 1237015) (lf 1237015)) (node (lf 1044949476249731208) (lf 7674728321559367811092) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 135256306770130) (lf 900809545336029200)) (node (node (lf 99517413499013) (lf 7527136372163099492404) (lf 99517413499013) (lf 99517413499013)) (node (lf 16309182611) (lf 17181474884) (lf 16309182611) (lf 16309182611)) (lf 66528440393833) (lf 12215148598))) (node (node (node (lf 2617368583) (lf 109960827043856) (lf 2617368583) (lf 2617368583)) (node (lf 3154485265) (lf 9371900864724097204300) (lf 3154485265) (lf 3154485265)) (lf 17248821457) (lf 3473693)) (node (node (lf 96217938911371) (lf 9371900839435329765406) (lf 96217938911371) (lf 96217938911371)) (node (lf 8523341871) (lf 127552476479496) (lf 8523341871) (lf 8523341871)) (lf 136904835670185) (lf 3440993)) (node (node (lf 14429642887) (lf 7822284272944942678060) (lf 14429642887) (lf 14429642887)) (node (lf 100344237589254090412032012) (lf 747687701855387684) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 136905641320629) (lf 10940039198)) (node (node (lf 127005875364007) (lf 9150593965840568942644) (lf 127005875364007) (lf 127005875364007)) (node (lf 9003002017000365523092) (lf 135256305746036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1040507) (lf 1135012667535679552))) (node (node (node (lf 11342585993) (lf 7084306415907579953182) (lf 11342585993) (lf 11342585993)) (node (lf 64325255864357) (lf 9150593984532266614870) (lf 64325255864357) (lf 64325255864357)) (lf 1990891) (lf 3326247)) (node (node (lf 44531361882121) (lf 8264952085320225423400) (lf 44531361882121) (lf 44531361882121)) (node (lf 112713432342661) (lf 8707601870102859120652) (lf 112713432342661) (lf 112713432342661)) (lf 68726792429613) (lf 3342703)) (node (node (lf 1302559) (lf 9371954890327439704108) (lf 1302559) (lf 1302559)) (node (lf 14027415695) (lf 135250937036836) (lf 14027415695) (lf 14027415695)) (lf 2023543) (lf 1144006675268616232)) (node (node (lf 31338833158153) (lf 9150485880549023481910) (lf 31338833158153) (lf 31338833158153)) (lf 12765696389844770111562) (lf 140754603131102) (lf 1135024762163740739)))) (node (node (node (node (lf 1204363) (lf 92368640737296) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 9371864829330008408128) (lf 1417261) (lf 1417261)) (lf 16980386013) (lf 3219847)) (node (node (lf 81000834017446539126980612) (lf 7379508364282998194206) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135252212498582) (lf 2097275) (lf 135252212498582) (lf 135252212498582)) (lf 9003074085041038983332) (lf 3375425)) (node (node (lf 3556941829) (lf 112161460944936) (lf 3556941829) (lf 3556941829)) (node (lf 57729259970569) (lf 1153029266276384782) (lf 57729259970569) (lf 57729259970569)) (lf 17114718443) (lf 3383707)) (node (node (lf 1351717) (lf 9298113871936450363438) (lf 1351717) (lf 1351717)) (node (lf 14027399313) (lf 15570108472) (lf 14027399313) (lf 14027399313)) (lf 140204310421719) (lf 963869282075697204))) (node (node (node (lf 13221568645) (lf 9297969740255699828752) (lf 13221568645) (lf 13221568645)) (node (lf 3154436111) (lf 9298077857433082495048) (lf 3154436111) (lf 3154436111)) (lf 2089183) (lf 3244303)) (node (node (lf 25840603766799) (lf 9150449838557864919070) (lf 25840603766799) (lf 25840603766799)) (node (lf 2072769) (lf 91268592222216) (lf 2072769) (lf 2072769)) (lf 1892519) (lf 3359063)) (node (node (lf 47830836371463) (lf 9371729710346070769708) (lf 47830836371463) (lf 47830836371463)) (node (lf 13758980235) (lf 6125057705276382412822) (lf 13758980235) (lf 13758980235)) (lf 68727597867093) (lf 963849490866397200)) (node (node (lf 8412526040113556504708) (lf 9371810779537410097204) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12544308438262509879364) (lf 127557308317776) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1693419988130267192) (lf 1144014371850010678))) (node (node (node (lf 1122439) (lf 116557896908816) (lf 1122439) (lf 1122439)) (node (lf 4362444841) (lf 138552156323916) (lf 4362444841) (lf 4362444841)) (lf 827427) (lf 3408159)) (node (node (lf 10671480967) (lf 123155906297886) (lf 10671480967) (lf 10671480967)) (node (lf 2105537) (lf 1153055654153191432) (lf 2105537) (lf 2105537)) (lf 1117020816129196200) (lf 3539297)) (node (node (lf 118209782145171) (lf 9371810775139363586092) (lf 118209782145171) (lf 118209782145171)) (node (lf 130306155323589) (lf 1153012775078117412) (lf 130306155323589) (lf 130306155323589)) (lf 139104933028053) (lf 810740295393411107)) (node (node (lf 1384489) (lf 139650057355316) (lf 1384489) (lf 1384489)) (node (lf 1540295950055694418) (lf 1153056760107286632) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 14020088513050675347548) (lf 13690830883))) (node (node (node (lf 1138699) (lf 9297915704756752678942) (lf 1138699) (lf 1138699)) (node (lf 11363716797751741530132) (lf 138552827412566) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 1876069) (lf 3195187)) (node (node (lf 79724190736521) (lf 7084369471799921393704) (lf 79724190736521) (lf 79724190736521)) (node (lf 117111747289221) (lf 936825693676175372) (lf 117111747289221) (lf 117111747289221)) (lf 139104127639725) (lf 3309941)) (node (node (lf 1288081174635470862) (lf 9298276000423524368428) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 16040730767) (lf 1153052357497307172) (lf 16040730767) (lf 16040730767)) (lf 69826975260759) (lf 11543085091)) (node (node (lf 7046766601) (lf 9298113876334496874550) (lf 7046766601) (lf 7046766601)) (lf 1827027) (lf 141304359002337) (lf 15033172035))))))
set_option maxRecDepth 524288 in
private def p22281 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15c11f84a5038d1bce24184c285df0d4417746e78ba614c42e846e5892e0c1a371c1fd03ce2d6a260c4b903b1120624084c08dc3191400746dd897e0c5a36dc40f08910f2e19683ca898b129426246d1833a30f222fc05908bd1b3e2db8c7e8d9b175463445df8baa177a0d3c193034d06ae0c981aa85e30b8417841c3832a070a0e3c195038d07160ca81c48bd3175c2f445ef8bae17ba2f5c5d70bd51b2e2ea8c068bb717542ed45dd8baa17722f6c5d70bd91aa62e08ca48ccf1aa4333465b8d52196a34ec6dd0db5188e34e86228d031b4434046258da21892327c6d10c9d1ade37c86b68d631be435846418df21902343c70b0d0d1a0e38a86828cff1c5433f46978e3e1a5a345c71f0d1519e6379867886731c1419c467b8e1e19ea30dc70d0c35119e37384668d931b9423346b58dc6119a359c6e108cd0fde36783f68d331b341fb46978d920fda341c6cb07ed0ce635983388d031ad419c42b98d320ae233fc697057109ae341826a8cf719fc13546798d0209aa10ec6790439188e33d821c801f188c00746218c42003a30dc61b001d1896312800e99a711dc2864c9583363252323c4b30c8d07660ce81d8837f066c0df41bd833606f20ddc19b037506e60cd81b8996710fc65940678976019a616c069185933460a48024999f0ff41c543cb807e126c389830707960f1c6604ccd89d2142a65ac497196919de34e8676997307bc65c44b586760dba14bc4b5052d324e21d85fa898b07bc2dd8c8118fa131235cc7150d710f361e68c92848f065412381c6839306540e44cb9832a129465c42978be216b20eec065033a0a5c0ee4ca5892a3292665c0db004932860ca8ca0999312dc18b4c7989d6101231ecc790c7932ce29585fa87d70fac6594387870e1012033c06707da0c5a663c0ef00d9331621083d28017002c0624cc380920c2418383cd198131762148c5c99830cec2024cbf8e1a18f2378c7050de119be33782668def19dc34e86f68d2b1c7c34a82b8994f12c46534cbd886a116263dc279077a04922b8c19d0ae10f662ce829e87ab0f541fd83d88cdf31ec33746498e1a192265dc30d02c9117e22f845b19730a240e44cb5808a32d265bc33b071532060ca8c8089f7138c27d4cb586ce0c1a653c491194d32ce1f38404996310e42024caf808202c2656c4b309b532ae2c6847c99530cac26e41db833a076a380c70d0e0102d600f80b4990312ac6404ca78656136264fcc9f0a15329629885e10add328e329865e8a5b11dc2964ca18482071a64fc4770add1c4e1968712993b01240b64c9b875a0fba31cc6d10c71326625d8c9780be0c5a31fc7050c7d1936379864c826706cc0998282984f175c21482d90bd615d65f5817c8ae301a461345138b2e17d2288c57508da15c2235c51308d6144264ac49d037d324e1e48404992302240574c8999122efa647c46908d614b2646c49706ce144a645c497182d32265e285bd173916ce04480e48b5f16bc23985b283bb12f40ee4c8788361074185469b85721aa434d4723852a1c8c346c70b0d19321604480b099070ebc29b46fb8e1e1bea640c28b03912f5e00e847c97472f5c2de8ba28dfb1bcc37e4c7f8b722e7a319cbf50c65218e431883f0a7e20e2431c5410a86218a335c66b0e1e18d263ecbf50dd131ee386867c98f31c343194c77877e31d638b86bb8e161aea389c03f061118a638986290e131b54224462b8c561c220d4c19303510bbe170848306360bba299c533080931ce0a9843d030502de22185f8816702cc00980b698e31084179836a98df10ec2d485f698db163430285f698d715a42ac847c98d313e42ee4c678db61b743524c658812111a631c3e30d871b0c3304c61887e147c2fc461f80920c1230ec00f0c3e187262fc58d0bee0ffc29b4c5d889617b462dc71d0da5316624883028c8f124c10284dc8c4f189c3234c57888a064262ac42106dd314e2b385ce865f0cbc628c4b1062d313e5ce8bbf0b762f1a626cc1f0d211a4e37986929897108420246438e1e190a377c6e90e1a1bba624c2bb0321311e24e804b060d307e387866a8cbb307c32e4c45883a0cec1cc836a987f0df461f4c3998721972621c515049d18c632e863118831b4c2254c3f86f6093a61ec1dd097212f42fd4c3b833a077261cc71f0da530de094812f004930d6071824e986710841e84c319842112a617c43f0a5617e2616c19d097e0772615c41d07460daa614ca5b0bfe297a356c6ad0c8b1bcc32246ed8e0a1bb2344c41d06d518be31786888d571c3c3554c27897e076a612c6d30d7f1c7c35f4c238ca61b52610cbf10da9307e38f87108d8b1b7436246c38c561b0a357c6af0da219b260ec4d7066d306e343870b0ca9306616782d71311305e274850c982b1a1c385871689c312bc26c44df89be11a42704c138c5a1c62608c71d0e21303e42b826312c5303619f84049817099442b4bf98baa2fe2604c5d50832301e2a085da980b2fec16e4c038d42194e38a86528d0b1c543424c0187560f0a5ffc1190a720f4a5fec41902e12fee5f886a097f310642ed4bf789360c225fac70d0cdd1a9e31786a697e70eb41e94bf18e2a1c4a5f7c69f17db1c7c32e4beb8e4a199636e86648e3b1c7c38e46598e3a1c7c34f462d8c5a1962227c40f02e1113621582cd02f90fc622783f10899) (q (ReplayFast.packedGroup 6 0x12641b1437380960dca36ec0690db932560258c949b430b645f6871d0862365c0be8577026e0fba0e7c527039e09326a4c4171a91367e20b82dd180635226cec457074d366e218871117da1c740bf8d998486343a6cbc2d90bd536560e58298997310b465c4d93886e17da6c8c33b07320e2a6c7c4131a5536362188bed0e3a05f414685ea9ad3105c6b44d8b81c6060a6c4c4bb07ce0c5a6c3c42908911c7e38f836a9a3f347c6c2c619185d360e21386da82c7058c5a04d81883a0e6422c4c6398c605f2241c4430bf6054424187048dc3020401786e09aff112462dcc5b0bd535f622185f699cf159c6734d7b82a20a626bcc41902e5164e29285930be535de19d839906dd35d60b98d738cb61c6c2ee4d718b2a1732655ccab071535be02483cd0d7935b628f847c9ad718c40bf4d69813205ca655c0630b652cfe2c98caa86c7010c11981be86b70d6c1b18404816b010405a4af58e1e10e419884910e262cfc21083ad19810cae248832b15ea01a41848c51193f1084245c33b0a610d7e24a8c9e835300dc24581a886670ccc1af4d6786520d7a6b2cc310bb906ee02181ba8017002c0a241bb893208cc0dd463383d208fc1448c070c66070a6b1c03900f93586218817e9abf10642ee4bef97de0b72379c0690de5357616d81908cdf09043378b708dc31b840924d5b82b235662ce829c9aaf01dc3a14d55841613722a9c5530a6d335e2188cd69aa720bc4278d5184aa20921afc49706be0c1a6a7c05100d9027e04080eb013d35362158d2c9a970b3416e4d49813a05ca6a3c1cb04253516098816c9a87125c24a83ce9a83103460285dc8d471a343514d3f89da101269ec19d049534ee21485d7081e1a0a69cc4290cae316c2244d37881e34aa32bc2d30cad34d62078d2b1a67308c2244d31881e34ac697cc2308951006201840107dd34b60bf8c3998721122695c09702e534a6214842b1185349e19d8370819f07340674d258a560942691c595087617da690c439029a0fba68fc595196527de0e5829e938b16a468849af93ee271415489ae93ef0abc15089f69a3b072c1264d1b97e2331a68cc5410a86290a68bc40d0d9534561da81169a2700ec03e4d1182b20a72687c2d9086217b2686c343011d14b6239852c9a1714d41dc4221844209f2684c0b91885341e2cb85f69a0b072c12685f10535195e21486568d9b10543664c158a923052681c343019a023a680c1d50531336e2168cda99ff14e45fc4cfd859e17aa67dc4e9092a142a67cc5490bb533ce0538cf299ef035467ac52b049d120e241829e99e702840124cf1835a082a677c40106dd1af624b83088c5f18bc35e4ced8aee04dc14f46b788621ada675c3d319d3100c1b74ce782620f4a60acc150bb53396346866099c7126c1834ce18e3a17b266fc3b1022d033e067824a99bb196c35e4cdb8af217aa66cc31308f9270629f85411381111e34e844699af0b642f58beb02fd305660a827e99ab0eb41e74cc78a7e2fe2661cc110bb532e62c385ea8d6f0b4c32bc57b0bd50d5e32b835682eb048c0ba46578d6e195a654c6cb12911b163628724994b0f4c1e780490dc9328609b85770539198e0e5824a8c831904331470f86621c3a626c49119512c565a282771629301e0278cc696ef124466144a180c21282241c0610905069e13a81a6870f12741c341ab83e6122413d806d0cd606aa05ac0b502692dd631c806c96e70114182438780960c220dec20503790e061c0838696e312a46504101820232425a2c277091206aa19ec33d09dd2c5662682b295eb0cac18346f3897e0762377c63b013d072602c828903911bae1fc83ee8d5704c45f945ad829a045a298c3ad19610ad662682b48a3b12b426c41bd892606f416081ba898312740de44a380be01f21b9c49d037506e601e81b886db0db41fe83728943092425c8c3a89070924260403180622c5222dc6d30891032622486830da900c637984a106322dbc25f8c07194a2d145b0848303fa03cc251845b0dd61aac0188af5020a207a063c3ff08060e2a002c0c9000a031a261c4710a15128e2da81fd0b7616f45bb8b7516f214c45a185ad16e6179c25182430a3a1bbc2614b4586622dc2379cb15094205a41988b590632015c3718b6116e22d1465282890de532961968b6898ff0cec1b44c7d883e1792634c059197130f634b8650980f01ec25042978a6a0a5a5a4c41b07a12d0e29885c1052d1bce25286f303910bbe0958116806300c41774b418882060a349c693001d132601780c58992031259fc03f15c7124418344a180be1b7462884a100720414106807c81170e2c19d808b016118fe321864a8c43211c0a08866899318fc31044a189422c52263c3d108060daa250c70f0941131619d836a89432dbc25084c702d2017c64c86dd098a01545b48b7116ee2d642648b60898b2d1c5a08b4316922cfc24180570989132624184c4898f017c6288b6906362dc222dc4c908b6131a38fc49709691b8e3718b608e1f017c62844a180be314425047058886060a250c05f007e1c3c03e80e7062e1b742508b590e0a1b8c0f58b628e2b0cfc047470f96de1c3c57180f90e291c3e387871583be0c5c36e84a10e091c3e0768af48e1b123426e46f398fa1bca385c69f05b91c1658a8b5900ae08fc0e386730c7e03140408af48df3) (ReplayFast.packedGroup 6 0x135c36e4ae1961a03d456a4a7794ee2b82668c0e3028d07366c580e3049607346684ead803e00540584e9f857a1a1a684cbed0e3a34220a3ce9f028e1a1a755c0eb07ad051e0738143857a0642003c147000e050a6d1cbfd17f204646d14ea98ca639d2753ce75182631325a0c15116813a960d7807504291c9e39087271b6f39ac6db4ea386fe2d02750c59d0ba13a7e0c38ddb145d306e0918c1a9d3b06bc05682349d3700e40584e99859e3a5e15782dc9d2b1a7c38e8cda9d270a8415489d6940b0abc5024e91844e1a526e2ce8b167d1a1e3438dc49d1710947454e8d9d1a17ba53dc42f14f53a3e2af85cc9d1b14541294687857e1a1a745c5030aba179213fc1230a8609fa744c55f0ba53a162af85e49c2317f470846878d0e2a12733c4d7042538ae0e58e250cca1c946878515049938961eb8dd98172198a6d1c53917e535760bd81371b291a1e4b886871b46039c6ae4da38d0e37647128a2f1b46196c38d8e2b1d0e399a715c2571349389671289a51b4638ac3284dd99d0a28bc6d1865b0e36399c2cb86051bb13a166d186510d0e237c6ff8a868d0f061c6e242218ca2195434a86870441399e7428e669d0f1814617472385a6161c3918cb89d0b302454144838b2e120a741cbed07ad3a066ff8711181139fe0ac8439193539f624785729cf70eb42108bfd17fe2fe273cc4b31b9909ee13d8bf89cef158c2e94e758826048c0b84c158832048c60a4e738d4239c616482dc9a130b646844dad85a236b2737c65302e1130602584c09cdb1954343827c9cd7194c5f88bfd19cb09e45fc4295828210bc14a8ce502f939a673489b1055a27aa734c2a3054e26e260dcc1b04fd399e25c89d49ccb158c23e4ab188322ac46bc4e6383ea07cc5634a778af6161c53b4e439c861a7a6e0c5211b8136361698d8d0ca1398621882d902f9358616c8d8c87af0b646b0437188420dc420183d69cbf37fc34f4e5d89f2296a72dc44301c6362c19d852b196639661c5839700cd395e249848f050537166e28a2e9cab145405c82508b6315c4128447188ee11c42d84c3385e630ca729c19d04993946665824e9c9f0d042984e4d89321432715ca03150e38ac46f4e4b8a4614a423e4e4988e21432715c71d1c560b445f68d610172093a701c16102b60092032c0e31b16076c032824a89730aec701428f85a610c46c8828f02f9076e127824b0972076a1f6c4430bf60fb43824e478ca634aa362c6c507bd39161da840499b30e2c1a08cd89bff10c416c8bed0e3a37fa61dc20d042a017461d4e438e3a3642250c12d094139060228c909c7f165c14e4e3d8b6600446484e3b97f62fe271cc5a90539389612b89709bcb37946d14ab18cb638920fccabb156207e45604e378ca20b5c5f68dca9c6b300c16e4e338afa0eac631c42f18c538c62d98011190936fe6df8a2e80b7016c02e824a9a0305546804e2f887e17e42fb851f0b4d38b60fd81ff03d22e0a715c5151a1d38a62bc8cd69c4f0ecc2c785570a6d380e7018a2e8aeb0b6421885751a1d2fae16c8bea95c32cb40778ae09c2f024470b4d75883235d2712c71b0bbd388e0b4820a9c431b445a04e1f8af6335a70ec6531af1164e21f85931ada17e270dc42f05b232e40a085749c3304640b64e178c5a35e25f5c24b049a02e428a8beb1ac13856127824b0972384e02e81da97d72fac6874e118b2e35f2707c41506a61772675c42119d5018622180609c1b059c6c54e0b8ace382609882829c0f15940da82829c0b01140574dd39966374c25e824c894306cc141406180c212846e14e0385823712700c4d70ba537fe6c88ca102f937f61fd840306e137d61678df49a13343c6848d609bf7054c6c54df99bc206426fbc419012235d2677c3f919dd30d62958c349b9710c46e54df58e221c6c6c68db69be7053c6684df180b601f26f7c5971bb11b4606f86d09bdb039c0c84deb812231526ddcdbb1b0937a616a817e9997038466540dd883237940b840d781ba035a0dbc1b7025a0a0a6f3c0bf05aa36ca6f2cc1317f1378e03281d89bc305446c5436988420da26efc28306e60f526eec13702d9225616582cd11291b4606c802480c3077436880610e09376e12e89a48943128436880650305376621f85f681af035c0124c938b2a324a6ebc34109dd375621082f31b520f3a6decdbd0ca135ce20c8d731b4536f65f6817e8b4f169c6de4dd3849a37341274dd18bf6101425d853507ce16c2457c2cd059222ba6e7c0431921373603081da9b9702fc0bf4dc9828205e248ecd691239371e29a847c86d30bcc1b44dc584c625c26e1c4430bf53706293847c9b7f09944964dbd8b4211f26ddc597196536e61648c049b6f1a9c16e4db5823214e41ea4db3885e05fa6d8c39718e136be290833c9b5b05046d5c42f02f936a620183689b4f04c41ea4da5836a08526d1c4191a55365e17983d48b3716442cd847c98bb10e41c541ab806606aa319c5d718b9014e02986328e3f0cec38f4d5184ba3542690c3b51a41069e01981a684d706641354679833219e233dc1990cf508760cb821c8c47065c311433985c60ce2340c2e30d0136462188d9699730b4c65c4d81886a36426bbc4351b01164e21f859299f310746bb4c4d882233e25d1c4b118991be60f586f897432e8c2db85bb1741362e2208d8a86c7))) (q (ReplayFast.packedGroup 6 0xccc1ae8359079a2fcc197801d06f61182597c3190ed702d425784dc80a700b45c7805316a51d8656d8bb7063a2f22357c7650ed60a843b04461884233141ff833d1b8d0bb62a7846103910ad611581a8816b0ad42698491091a124c26885c30b8a15dc05a8b5d0d5e0a0c08c8a3d05da246450982a713ea16742cb8a47165e293a176c5c509222edc5e98b3905da28f42e184930b8a13442698b65120a019c2b88b5305122e3a5b2c5b5050a2f6458a8b7896731abc269849317a6382c4914b2f885a33f43908af38ca62ff251ec5c517491abe26986af17a623e2223c429088e33f2357c5c50b86124c2488a3d15e60f540b586ae95e72bcc2e28b2f04ee2e92597c49316f12bce26982b5122212442e284d10926123405a8b5d0aee2bcc15089050b3a165c4958935085a2fe46088cfc95e717142e18ba8947b17142e184d10926123424884d3056a02d45ae8a3d1442248c1568ba4947b15245ec40b58586372c1628e8b016a28644dd895b1426244451082e903422da205acb391232270c5208963147a0ab409181a1013a2cbc05a8af296732d9447c892311de247c091809d05d22ce405a8b0696cb2e141568b65176d2e165cc8b6116ca06844b382e912c92d964e782e913952d762e284d3056a28d44998ba5055a27741608a351266097c4bd4ac982320f521e7c40307fa0f3a561c96709f2294a55cc3ff08b107de0fb8857071e216a0fbc395072628f20f6cecd1ac507960f28ab91592078c56141e583ca07dc0f68b5c83cb2d940f28b8498b710a462d4edd88420f3a357cba50d5e2de215ac2b517a717142498ba503e22de2357c1f715b511fe0558234856b17142e184d10926123424884d31dba2f4c16d847f0b6a24645db86af12460bb45bc8bd9174a152415a46af976e0d1c1dd8b7917b22e9401b8b450d5e0bc25e9c91f17a62de45ec8ba509f209dc47782c111f10ad615a8b449dbb134c15f89329db7106c5f94c799a8631e42854ed997fa328c0be4ed79b0e2aec36a86df17e21a9c2ed85b905b937162fe8dcb1afa13f46e249298bfa24a276ac2d919b5372621384489b370b5c55d4d0d85a2372206dc0db1a1935960158b6e930b10346b242d385a62612670c2cb1b352b5e2148ce108912b2e565831b15ad38d6214842b110116b671a8172824f049c2d64113822605b2769c4290856109c46e4e85817e3a12768cc130d993b3e12183d69bd302fc6f44aa981de03ac0798aa8954303ec07c8aa09d9b006400880ae9d9710ac328865317da1b540bf80f308953b2602283069d5f3abc76480fb155d3b267578b209d8f11a418b4ec588060ff41e94447888e1c9262dcc5b0895338667086d29d87095c4af4ec1885233f2177c3b105dd3afe18f8bac9c5b18c41eb45ad876a16b26bfc15905312d6662383030c3e126c1414ac7943e026442a4ac19a6a257a553caa701f22b1255fc75d04c61daa55dc4291afd2ad67168ab503d607f455d4ab59c5a2b040f38ac683e707cc55f81e1156907ce0f981e916b13af609b8b5a9873066c61c404d8366013275dc307002e11f23e4cdad0f9102a605480249d730f1c1c040e5802600440724a0f8726283a75bc6b9077d3ad650d8d4912b930e60ce820a9707125c18145a18b420a6a5adc42b187205f2100c289162907e601e8df083df2d6c10081ef03f12d6e5ad8b8303c607dc0fc4b83970607945634b5b96c62d6c0f68ab6830306040b64eb3862e11cc1dc4eb1881a176a757c0ef01e62b3a74fcc05198d35ae21582cd1ad53a4e5f7817e9d0b0b546a64d2d88560b346964e7b884e0f7a4c8c95d10a2095c4c84e69994636b2732c01b002204d20bcc2d502f139762aa8e6498ab0cec055839b18a937b61c58405075e392a630c423087e31842f28c6b0a4a17e26e5c4231d0924a621f8c611251306e16782cd11c124a66e285f68443048c1108e748d170e6c26242918ca62fc46bc8d5f012224a2122c543183505e65f6868b0d2a05e41228290982f0eb46d04a318286062c43449cd8396035412545cb891a12542e5490f891a305a481c90314622762481c541139923de734890311ee0a844874dc79b8e1012106c20d041601ec26c429585a20a8c13482949b7f06cc03a820a9b2b09a469ec2d1052905d6209817499a3052c6ca472382821c8a0a1c1431d3e36fa61dc2d71b95273629f89cc8287077c0a146a38872368211cc239052112662348499187515ce299857285272a1472e897082873a7c07381430321051e13482c91ce21a8c1494143828630d40a3427b84f62ff260dcc1b1ce9333e21f89210a3e17ea586c59519352b862cb85fa94d314ac68e4a318a8629a2494c4f10469248621f847d0b4e14942fd46878b52326a0a1ca870d0e0b140a1491d854239c20e6cd090ca1050e34380e7028607344978147030e12e447b8ea71242243c16787271bc2240c1508cb91ce224a4350865317e239ec48e4a058af6390a0e6ce9f039a37b24dcca0513723a4c4d84a0594623a4c5024a3194620a944f54aab87f2333a53bc7270bd916be53b8ae0839b07340a386871d3e0b1407185ae94ef03e407d8aaa8b5f198c30a8d8b02d231cc50185af14ed07360a386871a7a3abc58681af19a234340e64b0d828e33445864eaf845e3aba69ec0e31a793abe0718b0d8496362c0b48c73042a) (q (ReplayFast.packedGroup 6 0x1f3c0c687430f4a098c1328771033a066c61c81690f020a643db847b85420a44739433383121d5a146c65317e22f52018c03102d908460ce829883df0b34167875a8163135c2e740238c12063420f818903de1e9423c847508de005c011847b016235dc63687391d761cdc10881350e76048c1748b3281631e94304818903de063400b8023004235dc0588211026a1f8404c8ae702461fa2108c47908de372c162850e83df1e940f7818f0ea60a8415687510e9a067414d829902d20b1410841ef8f4a18240c6818f03de10dc24d8d230bee170c357828d0f8a0a8439887b31bce30bc3c4428d8c12126c0c7846f033a005c0cd865f0ca61ebc2af83331d1238040b58c1483df06343d282c50e6a063c0ce81ef0f7e10c416c87d90ef21ea404b87c90ca22fb438e8e6107ae30ec14680b91d1a1e2a3ecc2a10f6d1f2600b87af02de046419947bf8fb20a843df45c385460ab43d441ef8e6a063c304819d05320a6c0b48211033a066c2e181ef157d170e20f847508de31b426e42118c12107c23c846f033a066c10885c30bca35dc2874735831e06740cd873505420ab43988b690e511f163e487a88f5f1f141508e750f5d1f1673a87c487b305641ec4b0d8abe2fca199c609083e372c2af83d50ba60f4c1998ab8900310ec58645c58eb6113440044db8b8a136a6cac5a91965364e130878096c7025c3ae4ae58542365255bc5a70be92ace03a81af04151aae2b586aa955b072c14d4aa195522a8455680f515c90806100882483ff364c0ff81fd03f62ada0ffcd9316c607fc5594d9383e2398a00cc019002202c25f7cbef02f935b64d78c471c15359e0988eda9acb105c04c85ac9ac71c8439286530cca3aac0b94d55873612d269ec39507e134662138c0482bb0ed40ae83ee8b4b16942cf847c99fb103c6c34ce3886a0fbc1bd83fb08b133762158de8997b0cec72c4b399672191a579c11915e532765f6844c98db0e7465e4c67883e10cc22c8dcb0abe3b6c66a80491acd2ffe3298bf117fa2ffc2ed4c4b873a26121e1c41302460f0a620c5251ad930562578d548e032d1429786690e02162a33dc43f18d90dc6141837306e1126e2cb8d92879312b4386404f89d20f22014c04f0052126a088c111050e19ec3258144980b10242244c018e421c94329866502fe1b865fe86e11af12fa62188b0e97bf19443888bd4976710642d68bb308bd2f566bc8d5f176702442788cf8961f0b645f6871d07ae17b405c85151b01294621f83410a3e0e2a389c03f00be0cb418b8713193e0c1a522c40d08522e2a080c0410201272601f8304918b29444e48ea71489227e464889f1d4e2312583c4190b59041e08380b2938334644e089c686a30b342078ecb02e502a6235849706d5028e05180a8869f0d445878b09069e2c1a587c35306aa2eb21a8cbc1161e0d445d948899cea22225e9c57919f92eae34f8d4a9753103c5d3cd8718ce191a5cccd2d04862b5a2f9c4370be526d621489b48dc7391c36a41e183c21b8a5c7cd0918812e362158d34971718a42ee4b5796ae07a45594af984562be25c2cb8517162f7c2dc8ba6971716dc2de8baa970b2ea45f485bb17b92de605c809102152dde116817296eb17f46f74b7198ce0b725b6cbed1b592da6711829896cb104c2a18c00878739d466e83c296bb2fec6a54b53859e3a5474c4b3d84d20a942be8d3c9673300c0b84b2f835a0a0a58ac2d715ad2b561678aba959b1b545f88c4c947b06b403e49e58c2a17324dac393089526be2b38da6930b107c21b85ff08b11e566088cc68ed709a460a41e183ea07845c6476182d22d3a348c43b080912de25b8bfc8d1f3b446a4466f86ae35a2335c197033219fa1abc09906ad191e16782dc8b5f194c5f88e0f1af112de6098d5e85e30ef4178449b81d201b2244c3d119c60f4a22fcc051abd0f2625b847c870b05a408b4359831e1842195c9af13ca26d41528a14863325e44d382551465080e02e803d040601f2176c49b1db5080643684f910b506fe412881f04be213a0d5c2cf081a3b5a02cc42b1309014e3b584de80a31a9434e86da805b0aa4738402b8676312a013c5c5165e01440138207171d009e59785c50b8628f418c802700a21d8401581df06fa2b6c18c802d164e2f645c78c070c8e18d45bc8c1f168900ae0ef8bbd170e2b34323837d16da2c7c0158c070cd62d12028c5b50b8a170c51e8b2f004e01440e08319176e2f645e4805915b6019c1be8053164d01660ef820916f200dc033820116a501460ef8319071a1d84104820700ce2e3c5db8bd916f22d4c01b828900b22d143348bf516e2070c5ea823f07122c9a013cb2f063228f42e185c506b2009c0df8bd9171e081c3238adb16f2019c5a9832b01f6014402481ab167906fe0ef831917962e2c103864715aa35945b7806706562d145a980450cda01442d78b74804f17142e1835917b2009c18c806716a6016459781df147a02d42da8af515b62f245bc804b070e0eec17680fb04da09e40df8b3d043e0f245bb83850cde2f52176c28905661a3c1768bf508bd009e51e85c50632019c5a98289165e077c05a85b504ee1224013830907760acc176c6910d1e1bec5fa82ec804f009c58a446185121e521bcc04906bb00fc0b6435986320d6457a831900ce32721acc379016a170c2578309060e) (ReplayFast.packedGroup 6 0x15e43628ed482df17fc0b7887914dd05be16685ff031a21e4437825d135621f46a5869f0d422fb4329817f01723604291852908fa0b144be809702de04646cb83d5198a332417e83af17ad21f615782c313bd21e60c682cd161e21e4328817f02fa02e409b887d1b0203cc075816f023205b43878c891686313a43ec86716a60b0c41d4879859e2fb4332869f0e4a3a6466d88758586274a263c42101ba2fe408c87191c2e131a403c4fd03c9200e0318c508ffb240c4eb8a670a922a223f4c1e319011f8620589b48fb70b1430a45f38c0617ca0e1c23f00ae070a29ec49509d6079200bc0170a791d6e00b875a8fb3005c55b47cf802e3102027c017009d028e00b80a28f93005c6e247c5802e24a23dfc0171bd91ede00b8c608f67005c72e47af802e37ca3d4c01712411e9600b8cce8f23005c725478b802e37022e2c0170b89164e00b85928f13005c7104787802e38ba3c0c01719951b4600b86d081af005c06b45a7802e169a3bec017167d166e00b859a8ee3005c61b4701802e33ca23ec01718d5079600b847c804b005c01240238b721c0200bc0170f9e079412f802283cb1dc43be81e4802f005c3bec21f00451d9638e8bed08621d940be4775881a30c4626476d99863b523b4cbed0e3a39843b2cced1b21011e02383d48ebf043402a861a818b015404080c48d2717841af4575993e1b72264c3af005502d605a8e76804f173401385d2827f061409f42b3859e10a453b413f857a093c28a82c50cc608dc3b282b310ee244c67b89170aea245448b8d5b121a0b64218876d0ed2039c09b813f02760a742bb85ef0e421c9432986651af22ff41eb808109910ace3b2824f0a2a0b143318775056633dc49b82cd0d2606344974693881e2b5a159ccf7049e0b0428a86630efa0b3414285751a1e37fc39287270ca21a7c332875f0ec635e45fe864707ae0204086802f05660154349477d8cc624d23bac7650582198c43e866310ea0b1443f824f0a2a33dc44082cf0e4e17b46ad842d10f11d9616082c50cc61d943ba887f10ea15041578729059e33dc4404775849e0b0428a82c50cc60b3467b87750ef223f43af8763086217b42ba8dff08321c94328871102e21994663810d07ae01546004779859a1dde2a082af0e511dd647d89371cbe3a623b7c23509820db23b2c2bd05820b143318877122a23d47408cf7122d1d760a58e3e8eb7380c6c54757855e00c23a9c12316711a1e21d86868ea3167473f45c385a2170a3a7c42917a51d360918b6485e300d4178468782b21a1a19ac41b06691d0e2118b0c82bb10f40ae47378836335224dc60309350cf6280833c828f0a840a347239ca639422e2c43919b1126624684988b4b0cec1cd8c5c8a7b10ec2d285f688eb244413188ee88df1814691420d87620f420cdce0b06e626ba018cb710891008e3c082bd004500860108b2b047e2e4a011c0310f021f3c162819b05821e943c882590046201a0cec0991ae900c60ce824d0712092a011c47b0bb2008c23a846f033a066c3b887fd0f6e00c4106447988f2352a287cd9907ad119e13487228537105c2d642998a8e14f423341ef854e0b72018c19d07b206740188597053500c639b840f0f4a008c0f78ed30e861d6c01882dd1cd60ab432f86d50eee05fc225850f01e60a62018c75b1da607bc207819b0d3e1a843528bed0ca62fc434e85c502fe113c13d844b026e02e408c838d00611d0e3d2873703de1c9c0ce8ec10aee0a6a39ec59518e61cee1c48dc28e6f06746bd43338122311211ec539047902be3018d228047008c057880683430a4432f40af85b606840578737059a0cca39bc72905821cda057c80305621dc423a846f033a066c106402380460b040c680ae834306340d044798d3e2fb438e84788e730a846dc85da8e630abc5ae86ca8e5b30846e4472b89e21772394ce3b05b9170e0a08e3288f30f5c72a8d0e88c310ac20782dd0b5a1a7c352809117da1a740bf844b01720e3408543358866116216fc40d089108f608c8eda84530c341dc42119c86191a0f2c0170a1e06863e780af8b861d0a02cc71d0d2a08f42f640218486090458b4017857e1e0416f8016803b11246118d78802f016400e8017033608b457c4017802e008408280ae80b3007461c80590eba062c6c9872a80b330e400b80210ee208b402c818b015d01660ce819b04562d5c0f38af0803b007415d805905be08a40f2818b03361cac0b481a104221cc41518b6683cb01640cd819d08f211bc28681e48453062c39640598452355c02c4229833a066c105805983161ca200ec01d1872364c3b8401d857606740cd8059003a07843b8401d81ce005c00e807d004202bc19a816b02d2063c0c382111b262d8c3ba87650ede1d342308d7905a210ac0798dbc80b31ce415d819b0e7603e45b78229031e061c02c473b802e008407380af033a066c03d8b69031e05a40b5846102860e543ed4461833a066c5b78afb15fe2bb42308ae88e73005c01080e7015e0aec0ce819b071a1ce40b4816b16d2063c0c3873b15ee2bf45818aef08c22baa39dc09700b31e1c3be80590e9d1ce623c846f0a19118613a84608e6f1e944018541100d1cd618383d08d5f10cc60b45c384c61e02287c07718710a66166819d0e5a0a8439883d90e7a10bc0be81370531008e0c78023100e)))) (q (q (ReplayFast.packedGroup 6 0x1a7c74b802d0d0e0022001c72d0856103c22e800308960e34036843b059a0b841d68423089a05fc09b80b9193617c42cf85a908c6003474b4463875a108c396840f001200b4006c6a10ca605c408c83d30ad21712004c4230d561e5a001c2cd05c20eec03683db0e5a103c006800900061b4c36a86df17da194c353844d02e23a5c016863f024911762fe880487830afc3e8432594ee2032170c2e10e5a103c15b87fe85c31cb4207842b08921b5432981730dbe1a9c5ad81371a9a118c03684650a9617f440282e10f8e00b471c87b085c31cb4215840f05c21a0c3e842e187820b84158856a85c305dc076819101ce1f44396842b081e112436a86b905ca0b841df85bd07821b7c35386d90d6201b41ed800d0012000c01681450c9a18dc6a7832508ba0b0c3cd445d8daa194c3698bed08b9152e53b87ef07821e9a274c07702d9119653b8601031603ac3a544638e5a103c54f87fe88bb05dc39680ed05b611342278191065f04dc43c41d38abe108c396840f0bfa372c0b8811907aa0f4c24b83ff0bee17e4274877c80db01b43968a77081e1ffc197854d07761cb420787ff0856112436a865302e204640b982b716b604dc36986bf1a9a01b42ec8a7708ca003400182e508c611743638e7b0aee162438186430df604942a5862b101e1eec54487d30d060ab4075829f0ee61d1c0e881d30d820c5a315c55f15391536396840f0ffe10ac22486d50ca605c435c86d30d7e01b42ec8a7708ca0b94231862b0d8e39ec2c487030c861bec2a68e750fde1fb45ba87b08a9b1cb4207846505c2003400182e508ba04942a683be8c5729dc197c7f90fea17f454f406d80da0cbc31582c30ca918ae396840f0ffe10ac22482b716b604dc36986bf05ca1b1c73d85770c560a743d8462b8e5a1bfc4da856b85861e62197c72d0856103c3ff8a9f056e2d6c09b84490da61afc53b82e50c021fe43638e7b0aee29dc14e87c080db1cb4215840f057e01b43e588fd0d0501b615f83bb0bb21cb4215840f05ca1b1c6e487ff0da61b5436b86df056e1afc329862b0d4e353473d817102e60cbc3d582dd1d2e16e415885bb0f2e03ac3b3806d0ad61ccc03b8a94865f0afc396840f0ffe0adc6e486df0d4e1b54329817105ca1b4c35f8e7b16b605cc6a683bb05860cbc74b87d0865f02442bb813701720adc00680030f32049416e8643056216ec0758635053e1d8c6a7872f00ee0744549832f02151e9e16187a69513180454f4a778e5a103c17282e30bae10a4064479f9cf61fda33dc42308fa179205ac43f0cf6164c05a85f68cab1f943cf83c18e5a39d409186550d760f022ccc5990b1e0792533c39b196d1d0e08c87428d470eb4351423d85ca0b8c11e49b585ca0f0a2d3c4230bca140c27e85a70fb2320c3c54937828210bc5f7492f867636c2122c269054a0912494c153100119be17e82ff0f9e19bc3c48cbd1b8521fe21f887e924301d46688071004924561cb8368921b165439dc73b0e09240e0fb844a879f0bcc1d283cf06d50f1663a83c487830b84172840907811ef615489c50f7923f6157888087c30f8464f87e290ff18642fb487d84ba1e4a3ffc2e505c610ac064472d81da1ffa37fc42705c20b942048c050a521a0c36a85b91d6d1a66206872d0d9519be337802a8d070b941718031056e0322337c3b10da1189e01f86bc8a530b9473d8c251a31122e2ff8c2e81db063c07687d086af0b84171866e847b2ff420c8c3c81ef2fc43298bfd047a2fe2076c0f70fba03b443e416f8866326a076c3570fc635dc43f8399083a23f429483bb09161fcc217816f1012106407645bf8ee2009417f83d08a5323f42da87eb07c22614294880c8aa32fa45ef406d88ca0034004800308ba049432186270c6a1bfc0368551056216fa191c04517ed03b62ea82e105ca0b8c166842f01da1a6434b86830d62194432f83231af203a40bf48fd900a23f440685d706ae1f8c17282e31206182440481890eb21064218869717bd240e1ab8d770fc523f61ab87e311f7180c6bb48f5860e1cda1abc0f70fba21fc1c8835686070c1418180111d8d0f8640287eb07c2202231fc63f02892206161879e8787150c1e144c785e6131c29c8dd5079e13c46fb8c7081ef03dc43ec1890eb1148e3298d6881ef03dc625852286af0b841718d69082e0d5a291c80d10fa0e7407b88810c121834218830d0fe61f44402852302dd21f643e87e2910303dc20f8c6c90fb03dc20f8c6d061a03dc304887d0862175c17282e3082e1a0c390818d0e8e3b5439f487f831a1d1243ec5d708620b9417184170d2e199e3288d6887ef0cec278836881db0b9417183f70cce196c0bf80ed02e503de07b830d0fe521e608c86c180f205b21f0c2e105ca14fc2088c77198d0f7e21b860308b103de217818d07be21e432982e105ca0b8c34185d515321d240b98329065a2a6c07b8a9087bf063c0c6842f05ca0b8c32f86c11b5a0f841ef81370aee0a743de87330f56175420c82cd07ee05fc32d80eb02e51b1e172814107c21b1c3338dac8afb15f4168814118c521e620c88088307035c0c1450f97da1c7428747e18fc221d66118d688d8b0b8c17286828a53104c29484330862107c1cc833b161e19440b9809119f21c7c27e840507660c4c0f245298a4610c458786511cea21d2291c4310756) (q (ReplayFast.packedGroup 6 0xc4c1808c728ceb0e1c11a464f8da21d9a180c501015a0df41c4836d067a0c040f241f7815a10e42cc83ef03ee0ecc180850103ca12d41bd833c864f11140308327074f0b1430c43278f0606420fbc59907de349c1d98500800f0c340034061888a054c0c84007888a07dc1d38bc90f12111430b800702b216a439d8190800f11143c48617074e07dc1ed819102ee37ec0a9873b00c217c41f88b4f17862e2436c84a90d621e4c3b18b9d000e193c33a81c918d201ac193479386562e723c4c1f7088a0e9c3c48bc88ed70a843b54789888a06440a98783921a1f6a3b9ccaf02d91d9e26880a500491d8e5c4828917391d7e1668e9683d32b140f48b808eb30e9c0fb8bc88e9713fc11a46d78dae234a3a4c25d134d1d1e222861917491bae1c98a188b330fec37545018a0e14040f244d18e2a00921b7c36b1ade0dba200c08f08020d142cc42d3859e0b5c16944cb899613440f2474587660fba39fc395141d1cce12e899a8e5f099443d415784ba26aa0a6c15702991cb674187108e07102c2048a528dff09744d446fd84ba225a37dc3ad0842339a36bc5490a7e229a365c38f18c905360a680248d6b061c0d24601856606943068a750d920acc0d288670c02103c0c3896d1502236435a8d2a8d930b1415946b39c8231fa282cdcb1d1e13f42cd428f80360c5a13ec33d03c90696159886714560b1428241a38e3a343c2538bed0b023584147813904fa068c0d286b28c9b0514326800e8d8f1f3c655450584c625b227fc50509fe079235ac2d91d950ace1598a7e86af390c01642b390ce0acc1ab818f0d9625b21abc2b3031e0d5a31ac4191ac636421abc3570566219c31a81890d6a28ac53e88d908321b1c5408d631c561adc50046c7859a1b1c2958bb31a3a0aa450046c7859a219c52c8d65055e1b5a35ac1890c6a08dc51587f111b210641e08a811c56358c5008d911a1e37d42c085850bba176c27184850c6d18d631a8a2a86af1b2443342b394ea0acc43386fb0dfa1bfc38186b514fa0d5c29f86c68e073a1c46c86ed15011bfe0c382b28dfb268c12b896c8df70af415946ed8856103416c8ecb1af203e40758e2c85670acc0c846e19cd6352a159c8670d921b2c4b68a2b14ea30d40718a81049e145415986d78582274a365c26314551b264d1825d14551b1e6f2896c8ba711b466940538b9a014c2e9462589e237f2291c5230cbd120e4908d4682a30544241859713ed13ee31284fa8cdf0f54015c44300560ec4264866e8d8b059c3c446b99822313235ac867030e1ad421588d88d6b103422586d514fa34c45f886cb0576251a2dec6810b791ace2c485bc8d1b0e546984683872e131a330cde90cab328c69b46438f9e370a320ce371ad118c6215863119b918fe253852f0c6f146c37885de8c6b0994495462b85ea31fa2a7c4850a9e1bf42c946258dda177a171c2e30611000e001875e818b000c062429980060a6230ec0030dc1003e001800e8c37000c30d45df80061aca2dec0030d91164e00186b48b13000c312456b800618722a6c0f91c39152e67c86bd188914a620885490bbd119667c8465188903f61eb864101f9119607286bc88bb031c1d8878087ef2f045c18bac87c3115c5db43c18c0630ba1abc38d07260e544b68a6314b2291c1fb8d7286a30e34263432586a203ac07c8d6a85cb198c05c8d5c8473197c330867f0d1a08e2170c43f05c10b8e00a83b885c317dc2c68592856f331c6108c04847b1b4c16f41d385b2175c5f6871d051e1a52076c4190ca21c445bb8d5e80db105c16c829b1b1a05ca00bc65f0e4200366c88ca11cc1000e001800d1009000e03687d10e5a005c21387f30e5a03b41928003001a01b443f85a903a60fc436f86a7005a1ee20e9c72d03a60e3c18687dc83a7000c00683e0802f03b41928003001a01b443f85770e5a103c17282e3019211242ea82b70da61f5c01886bf0f7a1e7a001c017064a000c0e987e31cb60b143c982550f05074e00180170e5a074c21387f3030a37ec43e874483a7000c396840f08921b543298d6905c1005e03687d0801b0c94001873d001a15dc00b872d0fe614a43f5400d80061cb42078d7d0bfa20242ea800d07821cb200bc0031252005c0e9880906ae000c0368e110f920b0c3d687c3123a1e720e9c72d0782117436a865303a635a411e445d8e5a103c001844b07260b860c28744847b0b8400140178e5a103c17282e30baa117411e87e3002e109c34b84638ca21b4c3888d791c1e112a00bc0170006061439f423d8e5a0f042ea872d081e0b941718697047a19443698711023235e42258bf90bba02441c6853909e233aa22ec92900050d5e352869d0d42194c34f86bf00061cb4172835708ba118c2fe80b71afa15dc232842707ca04dc1c4870488cb17f469187e51cea2202231c0030e5a360c39e87f688bb1a7c001872d081e0b9417185d50d2e109c39e87f286af1a84329869f00061cb420782e505c624a40e983570baa1a5c1e0c4270fe50d5e352869d0e5a360c3fb42e1830a1d22001c0030eb101b600181870eb1005e396840f07260d5a001c72d081e000c3ff400d8d8a1b5436d40038baa202403682e1075a108c0018325001300346a1843b0011003621d83ad084617942b48009802e34fc2fc400394ee20341e082cd00da0b8422e800317da) (ReplayFast.packedGroup 6 0x28c66480db098a0bdc3ad447d861e11f21b5c2ff06d50d5619d835484ff1d34317827e8ad336bc2d3867b0ad2149c3ec45c98bfa3a2c2af8dcb18be13f43be81e50bea12b42e446178bc61e1a090c10d024203122fcc43114f50d56722839b0b4a1e5c18a83548a0b3a2c28245e5823a19322e5c43b084a0cec1cd8cb71c8a0c54051871f0f9e0ecc3484279887e035413c4355814612d213cc52b14cd090e16d834700d905e672f82dc810b0614451406d94b628bc0c288df02f201b413c8355043e1fec5428243082a38ac5018df50bba2fe416084f3010a27521aaca850d1e25c213cc1790bce01b430a876d0b96027420b8a85134a33840e085db0bba35e45fe853909e20d540488119165e380411a89d5188e09e45cd45cb882e188c542406d945e06140bc806d013a237c121c92d04be25c41608243055a275204ec645134901b60c2817900ee172c03689cd11be280c2188417058227541508b39090e1f6a036c2cf030a25c446f809d0862105c0b9865117da05fc05c866300da280a2e5c2c50ed906c626981b1042906862fe81a08abb01bc01245138b2e2ab2243c1371c3108e63c585f88343341c2cb851307fe0fe42938521090e07942ae85cb0bc905e651781850c2e18ec5438417030a33dc0bc88df0fa22694542865d140608e453a81a11a462a0a0d0c417034108e654285d51b5a050416089d504d20a8411c465d950a37bc311ca8303431cc4311417999ee061430c88df134a2a140d08a750cba280c0bc89d50c8a01dc6168cf082f3175413482a1123a3a9c34f8a650f2605e20d0c679140636b43de81a1054e0a8449681ad13a919e633c8a651d4e188a33cc597087e17ec28f85250f66320c2e7847909a6191232ec5951a2118ee149876d150e347c61784170c2a1db46dd8a030c761a3c542463b92ea222c4b585dd0cba36b230bca2f058a185a311c2c113a9185e31186170cf22a1c5018185115e17f44b88a830552367a30bc61718de2a1a30bc2c50c2e18ec54346178c2e36543b6480985862752401c97104aa2692311c623058a19e64b88a87185e19e2311c6230bfa2a1a311c623058a061440188bb12b228a44f58e691a91200e0c28803115e0a6c16189b890072024401809d12e5202604e895890070274445896b129e1e9615487bc8c470b14311479587560f0a322c2591259049632281248333065c0cc86948c47185c31181850eda20243ca895912e6222c47682cd05620a6a3cacd490ca61a845418a2f11be24b41588d4a8edb25c433cc9a504aa28ba311c09d12e117be2a0876c801f19e40074585859e1e5466d44798b2e1e9214cc8030715090e6848baa8383143c3284147848617ba042c2370542247423c869f03822fb40e9814707ae02142c28623053123f65028e9891a70a843de43578af60d5a462c7910b61229e1be82508c3b043430e45f38c06165467185950be5226e16787271a1e1b8432f8ece910304dc0b7487d881a17722a7c4e30a9d164e2eb82d71b361a6c2bf85830b2521e6617898290e309744364863911a097c43d486184aa22323dcc7b91aa5203e4728c35135120362b38b2e901303540e58d24900b2b0c53645938cf2164a3ffc0ed1bea074c1128d5e8caf195c01647f990b634ac4b246e38dc60fc217dc2fb066d0fb629580e307d91fde18987b28feb05c43f9c11f023603123f8c25f11f11fbe68484638816118a3f6ca431cea271a3f5c86d0d9a20923f2c9ad0d9a24fa3f1c38f149d1f766a488248f8f0e4c437436986760da23dec2d1126d0f3e21083ce806b00d463d47b98f8e039c3de47978a5a1ee2364c60918cd164616687968aa7001c36444878b22154a178c48705e11f6e1668bee83df0b240f747d78172031c6d047d385960b3c166889a8fa30b2c16688968caf196432b47cb881e00c23e4c5af0d411916322800e808f311c02347c7931e095c4ad47c39d8626523e0ce270aca07921a2c34509dd1ef66a887bb84c624ea3dccc8f009d001e15e800687a32e845e640bb817a02ec2c441d783ae0f423cfc54311a9193e21185308a6f2b440778b2287a316ac14f403b807e00ec1e842138766084a24fc1b1093d057e0af8d148427168c29b41fb8426193c10541e983d207ec3cf4369872e14041b447b19abe2392261c46909851b6e5f686d30db51eb618985008f5713ac62e47358ac61cd23d3cadb01de2c9a3cfc1e7157907ae55e81eb15a11e762998e7c8d57108c355479b87f636a23ccc25d04ca23ca3cbc2cf059222d21fac3f51809001e16080068f2704dc40047898b520a7a31dc43b0bfa341a30dc61b0c750c9620783248f0722e473a889c8edf02b43b3476393c639d4539464f89261362318c3930c610e9e36a86df0d4e1b820aec15d10c90c060568e9d0edd001e003864f074e0c023acc03f0dc91b66435874914650e9e22283a68d63108c1a0834308fa1dc41e9464f800e193c180c30d193e0c02327c445000e315c49487da8b3f218c430883d064f3a9c4384301888a1d620fbce75106d05764208ea710e5001e16280071076217c753886c80c33a8c05b4007888a0644003831500c2193c0ae8577061a37ec19382c518e60df41c480b70d6101866fd830d062601840038327058a07dc2bb83010b3e31cc1be86b18d620e545e446b1881e231460c8aba8603))) (q (ReplayFast.packedGroup 6 0xd2074c9ff197229ca002c06503be362c0b48dfb01c60b0c0c38177046e0012014cdfb0882038c65b83970dba094a002c1a5084e11143098703164e2b6c074800500511c0e20785df88921b5419cc65302e5032622486d317da1b5416c8ad715760f5c730866b09c6129c2bf83dd0bbe032404383388c9728ac70d8a368c7b0dec12845c1874a31c22b2c33b1229034673786d4816f1594068878b016d133e1fd8ce8800b18f400240d18aca155c2e080d086d7133c26a81e481a31e2c6e140cd888a3612051c4210676034406680a306d6009212bc43f1981058e26b8214822304440b18225022202544b682570316219a318cd331a91025611280950816192c3188111057e062c00387eb18261f72100c3470402194c5f88d491abe20a2325c111044a17d40c580071032158612b888c812b04440c58561044a025420780070c96216a330c5e502f9192e2158de90cbe194c3fc4095844a04442b0864b0586327c003842b0cc2001c16a842b0d3a21b4412874110de1b6c0bf817d0186025234ec42b0db637a2325c0070856089423782bf193e103c325869d0cc3217c33089668d3b10ac36d82b719ba21aa325ce8510d9158608882250bea192c0c585608abb01cc2ae4561800e11bc2b088e68c97062c003864b102a095c443464b857e001c4728c9f111a20646f288e30a7e23422b0c429103234d4446436f94761a3c4af4355800e214c347882086a7308c602409588561034224875b012a1b520a2c089004904461128353058217d4112814506de15841aa840f0d3a10ac1658c5704b20954322896511de1754231807717da143c33d846102fe11344be85dd1d62030c11d813710022b0c29d81110d2915861aa82c50d3a1aac38185610c960b2c12a86a5973225f234ec2550b970b04446436f8bea08940a283550b960b041658127081e354412a830d17320dbc4be45cb858219722d2c42911cd0d561aa8a19058628d434785ca86ab22f416a842b081e0d5436d817f01720c342d28515162a28dc093836e86ab001c1aa895a8d370c346b6436f8b2a0cec1cd84391c4e2d6c6a6813701720c4c2cc85a5062a29443e087cf0146173c1b78e568cf71c4438c8bed0c5a05f42438bfc8c9717f46b84355885619844274145844a05141a9ca2b04aa0b044b64145844a0d4c1aa864b05aa10ac20787cb1a5a2d6c2248b990476030406186d50dbe194c0b9844f005e04340a282a9050e2a2c2ea869a8c9708942158a3514660adc20687cd05aa18762158b5b0c3a35321aac353044a0d5416a842b081e34b45ad84490182030c36a865304aa1f2c0b9844f173200bc086814505520b044bc4145828a192c2b587b5138a202a1aac353044a19ec20782d50856353422480b90daa194c1aa8a191a92172e160895a86ab10e421285cb06a90d4e2fa88d90bea089433d84450586186445e82cb11c6239420781ab11ce31bc45882a9005a3a7c6a085ad0d4a234434e809109e20fc41a988cd0842355232ec861117908960288982812b194c04a41638316154a028c2bb05821d4c32e87430bea08944c7840d0f7201444d18d830daa194c5f8887d16ee24ea028c42b024e01446a5893b059a1a3c076825f1356266c5f68d6111e611344c38077026e058c096816c8eb710ac2068a4508921b4c36a81d30ca6089c6bc47538bea225a112c897131e0b34206822513461d4c30dcebd1c7d08964c789c5059a10ac2ea893b130e03b40288d4b17da11341438695044a088c6ba4121881e0b3421586d30daa2fb43298120813f186c04f4121889a05fc227812102e51d4e5ad8141130d197615d865c8e9b17940bf465d934e17d43a18897085610343c7898f059a08f415b8bed089a05fc30ec5e50ca61b5416f45e580aa18740b8413988562fb46b0844d02fe16b459c81390cb904960178124812b05cc04a8171005e17923a1c2c3135116ae2d584bf053d197601780c48beb19742fa818713751bbe2138d3512911a4636a86531ad22862342c853056e2132312cd791abe0244312465d830a197233dc5530f7119e6214840f1a6a34e44ae465d830e190e16087b88b271f0c42a437197e2194c6bc8bfd0bba024408c84f106e1043e16b85d7042e103c6c18ad71b36291436986d50dbe145c2c384f70d2a194c3358593021e05c22fac1850be90bbe3298bf10c8504ae177812b022a33122ddcbdb174a16ec5e8464d874a131a322c25512f5190e5bb887c8c7715e455d46238b82190a2fac5f513060b04311462f8daa360a311c7bb105d17d62fa825d107517d616082db0f71051e21882d51a9219445f6871d1cc20f5c09b829d0aee051a2dfc4190baa03b422f8e910b59169e21085be8ad3315426485008ab3174c1dc424382960a7210dc4f11bd5034e5658ace813b0274517406d81a6068c0c5806c8433000c37741a3815614242128d5482c72fb43b283d703a202e405184d082b704a466f413d88261d4a069c0d3031628ba069c15b01a6280c0b18a8712e2202447e8a830542119c53a84310ff639c43ed869f0d4204f438e81d30ca61a146c8821b043239d40d1874314c9034e401824314b61094069880302c62a1c4b888df1c56097c49641639006090c13c8a5a82c315a42d384fd0a0615643c587d882b7061446f40d381a6058c2208d8b06760e6c1c5816102b6) (q (ReplayFast.packedGroup 6 0x95436a8bf10ca61b4c16a8b5b0276353406180c1042e05cc092809b023a28ec2ea8bf90a76003a08ec2d516b604ec6a680c10bae04746cd410f84aa2132032c26d000a044402882c3009a0aec16a8b5b028209544f9810f13e10136136800500a20b54014804d0c360192058c5390161019615d826d000a014416a86a512b50136136800500a2044416a80648053013413680050bea00a40288255117a062c13680050bea00a40888197009b0134014c40f04da0014088842708921b54329805105aa2d6c09d86d31a9a030c06082bb058600a41dd812b04aa0496342817102e61f54092412b85aa09b4342817102e61e1409240cf84aa19aa014c26d000a17d4014805102561972014c0cf04da001402882c30052103c0888d830daa194c5f8825503162ddc2ee8a348257062c014411d8afe003a082ced51465033e1368029000a044402882d5081e2d6c09b818b1b061b54329895b089e096408c84e911dd01965ad814112a100a613680050222109c2fa80650052013469a881b102e0adc40e402980ca09b40028111084e0144067810504aa0aec01441058caa379a067c40f1b063a1436a8823104e346c4144065800a0afc3dc404d84da00142fa888c800b0474032819b1c1606d409885671d8a001422282c3026601340c582390196033c0b2812b1ada135c7008c530c2a11ac3be858d0f1613ba032c11d009a0194002840f0586085412780cb020a059c47488db0d1e233c102862e82cf0474026824f020a032c10a82c3081e059c032800511ca1a3c0d588cd040a1b546e485bd11b9093e032800511c60854161816700ca001420788b1005a1a843298bf116ee1ec210ac2c302ce0b6c03280051122223c0d58214832f109c69a881882cf065c032c11d009a059c0cd80cf0472032c70581b50ace062c002823d058605940958d6d1c02111430a80d500c908f637d869a820b094c082423980ee35120f7c7110e322fb431686ac83af194c34240b7945a28e405b89f082cf0474136823903ae07bc16181670776103c11e84ed1b9229fa11ec6d50dbe194c35383251a962a2c158893282cf103c166842b04da04c41dd823d1bbe14e421d85db02ce093c388443b9b9225ba11ec40f0da61b5436f8bed0ca61a9c226823d1a9625fc15888f0847b0b342158685047907be215840f089201340c581ef05861b4c6ff80cd0aad07be0eb804d031619e20ebc23904da047402683bb0d56041421d81d703de13b60b38325881a0b3421580ed049f1a1464e41678262196c38d81671d6107be12f893283af0b3421583bb081e0c94226817f12f625443bf88ef0bca300c0f74105824e04c468081591a22075c6ef816d0b4615b4082807302060794012824f09da023a21dc26d023a01340c586ab081e0eb421581310776256c51a843b0e221c645f6862d13da0b44356c17d0d0b2fb42ea817f0332179221dc5db0d9a14e46628a1884730474026818b026201dc11c82c3019619e4356843b02da04dc2268bed01d910ee21d869f17da1a12356c42b064a1a166ee844c8197072c6688d011b7e009406586628cf3103c21584490cd71b4c5f689ed1b5a28aa2adca2d028227c211cc04d00ee047421581310d56094c0b68137047211345f6869f064a03b421dca09005a2a2a192cbed0d3e08f44bf802d12a508e6026818b023a1aac2228619075a10ac098840f146a08e470483d5198a0c3462342398a7215b42ad85db0e222fb40be8e6105a227cc21d82388267382c0da85670266049c71383248c27103c4814557857628da192c7910e45074e6a4865311ce1b5467e4197800a0aec45e4139881e0c941668139032e074a293ca8d126a0aa43318a0a86e3132c2e7411d858604720d9c6d51809047608e8371036514862698da486e314841b8840f046e09b42938121859a175421584491a5a2d6c36a86530cd604842f24527823a0dc4412818b12b514864bd811d823a103c00285210a4e184c36a8d8711cd149e002811d0a420dc440c80050d1e09e44664521823a0014472400f8856112436a86d316b63534335869500aa003a08ec679081e0dc44368a6d031610ac22486d50ca605cc04d81710da62fb411b811d0a421a142ab85268d0b10ac22486df0d4e34b412f80b9151624cc01686631411148621584490daa194c0b986d30a42088c5478dff03a62822293ca3b0faa0312290c42b08921b543298171023235243698bed0a42149c226813714fe38fc6d68a088a4f062c13c8a1c8a43389c2ca8c930a4e14843c587c11cae173a33cc40f0856112436a861397e217743298b768b7b09e4465457d80f2279433d8cfe8aaf062c06643f3890a03221b8c00505760dc21cbc30d12c50dc60738c5685e316f469d4253839635fa10ec42b08921b542ea82b70cd6187210ac0cd1125031673080c507ad08165f88cff06e106ce002888c817702ec10e41678a72377a0a8c679158102de16881410afa0fcc5ad404d888a001462440298d0a2142002c18500520014071804d02a21c140a781670506076c7038065849e092c29082050efa173a026c557016d00a61618187019a00166f08029016601946c58e0d01b605a43d784a1036601340028567042a135c5ac40298586061c222800501c6383430a80651c0e00a43c885570dce0a0c25081bd049500d608682f10d5a) (ReplayFast.packedGroup 6 0x25b2018c0310272068420782cd085611245ad87cb0daa04dc329844f029e047209cc031013e103c09c842b08921b5436f86530d4e352c08e891d032d0476002811c8273019400288a5111a23340e98d490ca61a8436a891d1b0622c434388d88063103c09c82cd085611245ad86d502ce04dc3298031089e053e156811902da053c03b88ee827304e40d0c065042d04e609c840f034106ce188877083430b3421584490dbe1a9c0b3891d0062065e156814f12a2198c4774139813e019400288a504f2327c47388d900a2218c33188b0813f027c5108139013e103c03281968273027c032840f000a04e4510842b08921b5432980051cea26ea0cbc8bd0856112436a8653000a0684102413991721e0c0cb86531a5206ca005c40f059a10ac73a81230ca2194c0e08b3917da04e436a82ad089a05fc6c1826700aa002c33e40c384d2030a0a7c40f059a10ac00287cb16b6112409b86d30daa194c0b88173023209bc13a822302da1a5403b81b9152d027e0a7842b013e103c127823912ca259c73a86530daa360c365839712d908e60a7809f081e093c16680e704fe294c12f82551b3e248c4ce82af054208e453589fd0a2629ba13fc40f049e094e2158d331ce9093e21581670891027e04f814e84731f9c20782cd085608dc11c869f0d422fb4329844d02fe05c43f981728473097c48e89231c5627f2005ccbf0c92002a10ac30d13a5059e20780050da61b545f68653089a05c409b811909d2059a04fc40f059a10ac00287cb16b6112409b86d30daa194c0b8811902da01dc0b3809f05420ab473a89011bfe249a0b3c7f11291053e032814f042a059c6c188d100ca39d4753812b0ca62394350891d11c62dd42fe8d23115908560a7840f11ce361c36a82170ca6085444442178cba225a10ac40f11a239d432986a10daa247412f844919fa38d433188b4840b39d44a141a19a92113c0cdca17024626da08ec11d1291065e44e88b91d4e04ac46087c5117d027e166842b068e103c3e58d2d08922d6c15782a10daa01543298e6b089e05cc73a811f023602040cb877b013d065e12a89fd14da29ac0d0899c82cf1b543298e7511a1053e00288a4829302440b94065830e0192071c5fd0abe1edc170849707a901960c28445000a019407181670f720fb46598c2f1c1a37846c580b3029e052406d8025032e11c430c806705f211f41ea41978bfa0b1a0b3c18702cd060e22184c90306158c31182e08307108412b83b10cde0494362416781c6396c0c287b882a710841e983d507620bfc0c141518842101419f85a681c7061c0b3815101c6061403281a5087a054c64d84bb062a37ec18681970bea066c102839507261cfc1318960840b103c2bb84290896111c62d86d505ae0b4c3298bf11326167468b8eb48337059c03280e3030a069421e8153193612ec18a8197081e15dc0a88ad506aa212a0a8c18702a2038c0c281a51bf6066c4af825d127d066e0b3806501c606140d2843d02a6326c25d8315032e37ec0a88d370cb61c6c0cd836f04ba1f920cdc263143d065e1d686b10c9d059e071818500ca327c35a4151830a00144158841030e059c0a8885c82cf01940c280e3193e219a0a8c8551a92095432988330d42378409dc91d109104ce43a844a81c7038c21381850266061c09d87e112ca098c50c413b94c225f43e38d3082670614002818710de20ec412884f00a209544238de1105d038e0c380e3027604cc4a8826313d904ce0c281328277061c0718185108e04ce6f087b881c7109c0c281870276038c0998151081e109c16482a1006104ce20781331b91038e0c2818700ca0014071413b830a0014377883a82671b4c36f871d0d4e32e448e885481c71ee40c382c71c1a362c071833b088210842af812507aa1ebc17e80db06c21efa092c12f05fe0f5208ecd491395033e350891c81870a842df406580ca0474032818510be098c4b3406580ca06140618187019e04940958dfb0e7a2642067c1850186019406785f50e7a39d432986a102561d240998830825739d432986d5025504ce16582551d2e209a095c3f50785033e6fd80c3830a030c35a84271b061b543298e75019d030e061818505b606942138d830daa194c73a8d35021f00144a440c3830a219c6c186d50ca6001473a883a80cb019406181870276043c09584290266255c6988395061a2842095c12b144d043e09d818700ca0614416810f104504ee6fd80c38186019408ec1871441030e032818505b60694061811d0267098c12e8938825725a412a89a0823b030c0328185105a095441140c380ca0014061811d04c625140288de1129904761318968818701940c2800510ca20e40288de1108901960c28065018610a408e83531ce9047608e80c2824b37ec2fa411d8852033e0c38005106e34d44a140c38186061c2c940c39bf6001406186530daa360c35a4065830a0b6c3dc81851bc20b6c03280051b061b4c36a871d0ca639d40618cb9106a098c4a040c39cea21046c7894a80cb37ec0d240519972196448e404d84d20a9413f40298736028c007c3b104ad001613680050576003c2fa865d00a1003e20782bb001e0134136800500a20b540148111084e0f6c5ad8449026e38fc067400f809a0b0c136800500a2044415d8065050a003a04dca4509ee0322007c4270892))))) (q (q (q (ReplayFast.packedGroup 6 0x33dc10e8a4b0316087419f82bf13850cfe19f821d01ce0d24509833f05aa10ac2078756869310ac207878d13120b343af82af0d421f6c2d68e930ca61fd20ebc1d70d410cfe10e833e85a30b4416689ee843b0c9467b821c858f26ec01689b2843b062c00282c1043a28cc1a4821d13b60bbc4d38a8b074e3a9c1428d8314d60b1c64f8a7c8693087418cc18511c5087610e82bf8582001210ec18505de0afc10e89bb081e10ac22486d517e20c6210ec40f0856112436f86a71a960b34157821d13b90afe45e88e50fa20afc45242238dbe1a9c36a8bf11812088c74b433f830a231a192c18b064a2a34088c325022206142078a3711ce34b421582cd01721f2c1588526864b062c19243278852103c5c742798852103c13c432582220c940c28429081e09e44714325822210a40c2840f08921b4c1778d09117a06ac472411183160444546811105de00140c28a37081e1f4c19282d3043a2a3a192c7d3055e0afc3e5842b11c904461778111030a28cc471840f0052269a088c429081e11243698325030a08942878110864b103c21484490dbe1a9c36a8bf11d320c666048a3485f30b044ef42ef858a0012163c38f14b9044621484490dbe1a9c369871d117a0b1c3a7811111490b86207802885a70b0445542c78fa63a5a15fce9717f6345a02cc2d70bae0162152c59715c2147c29287b319060dc2142c40d0baa0b342158d6b089608ec36a86df0cfe2fc435385db04e2352a13fc2ad02f108e63ae802484031f8c530400f8842003a0b3c2cd02cd02561ed8094823b10ac2fc409b843e026a082c26d022102d6052871481430284681402985962e62002c065013609fc142888d0856001411c86d50ca635a4100400581362594002810501360472002c029081e026c0028d830daa2fc4142897b195225e2014c27f081e0d1c0328029020a026c00282bf193e02d41598ed31b061b545f882a512f617542ee85db07e625f2152cbf10ca610844418891058e2ffc13d82a516c10b1e4418e6b1121043e04885de8137043c2158d35021e041404d8029057e09fc163868f0d06216a163c42b1a6a21b205ac6050169026e0878b8d01350a9664a8624813709fc42b810f04fe10ac00282a501361a34207883b10d618a4604409b854a043c13f810500520014215868f0bb21a34207883b10b6327c159809b1b0621bc36a86051cd62e92152c10f08561a3401482bf04fe21b2087c10f04fe019440c840f05a5043e13f8065081e206416388c6820b0414087896681772fb416c83d701761a52129c3931a5d043e08282a504a6043a152c065111a0416082827f00ca217c5c688d0820b0414215827f1a6a0a92082c27f020a0a94204806505a734ac32986d51b060ade18688d8854b0194002881904a620ea082c065000a0a1408282a5171a227a152c2d3020b0a14152827f00ca0014082842b04a620f415b883e820b041440842538812094a169c409058f0e5437142a580ca0a94142840902463a9c06888e48573360c75486d4854b09fc0148065000a0a14152846f107622944ef86ed13b90a9600282b3084e34d441d4285857e00a213fc18b0051034621580d1089109e6684845a84cf288c1748a14842f085c510424f89f228d211cc40b08960e4c41242238596226210cc8e511a2047c4524217823e28d2102c4e70a361a0437a41d3832e25420d0c69f123904e615087da823f2b346c140e3944a04ac51c40319476289c75389be8053038c01880b900ca00a409c80d5117a10ac4c782d502fe197c329811e8053038c0188065000a00a44ad88bd137628d42158ea7144206844278d31071a0e542638a1283431084051814b001e327c32589ec8053103c071803101720194002895b117a26ec21581a1144200a469a884e834339d4095865114662fb43e283d7146d00a621280290341028e1cd80a2834302e406a8d4d02cf0b6416a899482b7089473a898a81c701942228191006202e40d0815b01aa10ac166817f0cbe2fb434f81670ca6103c6b5810f0dc239d474b81d312ce25e42118653089e046420781730abe038c1e983a912ca25f41a48d3a82cf194c6a482551335056e21580b9059a05fc32f8bed0d3e199406a815b01aa0b3421580b902fe2fb434f865f021e1b8474b81d302ce25e20e9c6451279059e21580b9059a05fc32f8653081e35ac0878e75089e04641c6896701460ec40b3415b881e194c0b982cd1a96113c0e982550446089473a8e9704de0ae42eb8319135226742e489aa8297052c0ad41d3881e0bba0dcce7511a90686018806501aa085a0cbcd0f0a2a3472099c393026504e64ad88bd0856213c3758d3080630194222803103210416095832681870b2406140c58ca21c446d1409b8bae026a04fc40f089e05cc08c8091021601bc039816919be0092018c031027210ac04f895b1432103c318409f813e10840628139085600c420784490da61b545f6865317e2113c0b981190122327c1cd8d550e3e28ac2788dad1abe27b451a861708561124369871d146e065c0b381048183030410c41978f2e031a062c40f027210ac01884490daa194c062811f92b6352450c40c584f2039c0188139046e103c21584490daa194c3698bed000a26ec3e68a3702e605c408f811b0189059e2af8cc4829f0ffc3df413980ca00c445e411d993e) (q (ReplayFast.packedGroup 6 0x34406e843f020a1b6c753817f017209641c5810b0a4a01dc0378317012a23e2082c0050736029c0d18081014210ac20787e7024204145318595062a34840128073059a0c041b0872a82430b342078d83074e187206eca6f1d4e0be2068c0cf000a015401481a301020b84058c2251d4e2672040c40f000a06e40684029800a01541cd81a3019e0eec0518c5509e20b34215840f005217546af845f0e2207bc15680dd17da0d8434a817f00ee08ec4794029935200a45474055819e00141778055010202c4088c079059a0dc2058c0b114be294c75382c1139502c616081108103033c02a82ef014e0484186808101620b34215800514be2964530813913f205043de88d3054e3b644e5891f0232203209cc43f054902c620781628103029c06782ef00aa0484186838d0856103c0028139016202040d885af0e1102061868079059a10ac05382390baa16bc231865f08c202040bf4239951e29fc21f88d3054a2822058c079059a10ac053840f044a26ac4d489a311a6261c1b083250b2e2fe405888f28273033c02a80e7014e0bbc0908079081e11142f38615027207040b9844f067e046412c893309ae399c2e881dd0d8104e6215840f135204260848448824335b409082010222272c166842b14be08546c18a590ea220044fc813702710446166842b071e29344e189970baa16bc0884121881e04840b1c029133504861c78a4d1386265c3e4889a8223118c32f86a102fe352c040c23b01ba1a5202ac2ef000a0284166842b081e039c6b5844b0da61b5436f8bed0ca62fc4353844d02e6113c6a58055021a00bc040811102c608ec0dc85d5050a2fe434281990d2a14ec2c4828704d50446053842b081e112c09086d50ca6113c08c86d317da113409b82cd1ada0b440b6807700de01cc012814b022227720eaca6f0246277a0e8c9df055a24d20dcca6d024606c616089dc82c71b54329844f044a0424091899e82431b4c36a8bed0ca61134197844e82130b3420782150241027e0d88163183a06bc185408f814e10ac2078d6b089602e436986d517da194c2268173089e04dc048811902da1b0403981090372023c04f41b988060ff439a8ec4814710fc1cd800f014632dc2928568821f0e9417983cf0b820db418785550a79033e0c288bd000a029c0e880d519ee1114067810f00a702ac0d1839b0c2a042c03b806f00e601e40b4816b00a61d9c5fb84c507f6045a087c1d119ee06140dc810f061a3b4a087c40f00f203541cf810f021506e60e88cf7030a169400281d1030a0dbc06780d519ee103c22582ef03720b4c1678c430c6506e636a8653063206e2067c005014e074406a8cf7088a033c05581a307361084497810b0c2a1c7c03b806f00e6014c3b3855502962312067c00503a233dc0c280a703aa109c2148ed306921d44162823d116a23ac45582d1019d07562228005014e074406a8cf7030a103c0ea8079073e042c04881730ca6196c350871b05de18544728bf90a72380410e88e710f60ab432341d5800a103c1b7844b0daa0b4416288e483a300140e88239034606140ea88e4847300140e881a3030a315464f84f10472109c46c4239881e2e2c47241d1830a22f40028185072607440eac8d11d4e08720e8c393030a029c13781d1084e0ada0e8c0a7000a06141c9826f00f20284138889703a2001445281310ace2cbc12c887a83a300142ec81d5119a16bc12c86a110f6247473384d71d4a22c40e8823884e300140c2839304e20b041a942718fa6085416f426f881e0b446b6836f0d421b54225842704de2474452426f91b21d4445840dd84de09c406e4393830a0bbc472436f919a0e3c4634319830a3a9c46842d1800a194c5f88291089e2fe46238db483ab075410ec2c111490756165840f089608544724149946a1dd4510412b8daa1b7c10a86530d4e39d448e89fe82231b7c10a86a7123a0b741568906814f0014160812b0222062c05382d10856103c18c8448814f0014050821d073e052403c80d50216029c12581d5004a052c048818b19ee0bbc088812b081e05cc328813f1a1227841928a391d4e288a192c2cd055a118218cc12b0da62fb4215817d026e1b54329821d00f2386422741118316052467b81108447277c0d5c9bb06ae26ca095c18b030a238c0028185035604ac160889c8357052467b82ef025600140c282c1064904ae0c288bd029233dc177812b000a05240c2821d00f206ac111814b073e0354085824b03aa1c02111c5910eee23ac32b88b28357235c0d588d48293062c0a48a330446052400282c113b5088e1118319043a0e7c0a4807905de0dbc52e8a8b098e3a9c535436f85aa10ac2078a8b0baa118c5f6846106c205fc5fc823b04e21a5219fcce11c1d0c660a489a68447052418c42158daa36dc36f4149857e0cfc11182250292085410e414985aa08741cf807902910cfe1118185057e2292111c18b044608741b782d5067d0dc620780d1090e2d6a19fc21d073e01e419f83550293103c6e48d4d0daa02e4329814902150dbe1b8818b06dd0dc603c833e86df0014186898d0d320b144c943618e221c645f6862d02fe2de40b9433f859a0cfa111c18b043a061415b8005058a103c0c28dc90d32088c4604355861a28aa1a9c18511490d2618688dc867f0abc2304325915206ac455421d864a) (ReplayFast.packedGroup 6 0x103c030842908921b5432980a31cea2fc42eb8065000e0d1c5128a4517f212140648de10169018600580a3057229ba003c065000e103c17782b3084e112436a8653016e01841678ba715ae0ab428a80cd1a3a04aa066c2b9042a2492030c2ef081e001c159842708921b543298005057a001c15980b700c20ae408740b780161d8c08f8108813701942228df881270cec658408184ca248a032c0e3013602dc049808100ca0b140738007034a17d406682cf022226a2066c081131d02de040801d105d028e00e80a281370334040c0e301b2097406c8081012604142fa80df022e0d1c20680e7000a154c04d84290f9a02dc69e844b06a2284a08bc0d90102024c2fa80e7000a154c2ec8216816f0b5c36986d50e3a2fc42f680b70bd5043e3f08a168103097404040df820a1f8450c40d981b2024c2fa810505ae0074427821519f9036608282d7003a00142a9840f0c76024c2fa884f10da21ac02888471682037c06c82b910be157c0a5877103021b4401f83d4820b024c0c380930bea041408782cb003a00142a98111842a360a087c00b146d0376005801d01ba2152084c00b003a176400382b3084e103452b813302b90416002801d020a097400582c510e50416071800500160b1451d40e3830e024a06ec00b003a2b1c50f840f04a605ca049c01d012502d6160889d023e22e2049c0b501ba225c07181050212239421083470016239c3aa80050aa6043c049821c821f0e341ca84c7118d024e20682d70852112c3198c5b0daa146428b857f0ca62fc45ff817317f20ea4049854705e1042605a80dd112e0b142b04105816a0bbc002855305820862071c0b50016239c06e87e11199037640c80b5816a037407182ef0dda26a2071c0cd01bb1a7405ac0a3016a386c177886d081a211c21584491bfe1b4a06bc4e30c6d033600589aa816f15fc2c185170bb617742a384fa816b002c43740b1805a21aa053c0cd108d02562958dd28017002c61a80b68057035c05a87ae8017007400585f50129002e05b80a7011e002c0028553084e00ac61a840f01ba02c40c180e302661cca071c0050056023c0058553084e216c41782cb042a112c30985af02721a8448e88468163023c00580050aa6037408f8c3510be097405840dd800a0b14047800b02ee21c440740a7816e023c00580050aa600ac16280a70306085a053c08f0016029a068c2631119033e37f886c819b35a44fc40c79ad2266a053c0a70dd61a441f840c19ad2279a015c005058a00aa05bc01d0129029e047884e812b023c62b4007800e0012030c1f7109900ae015808f019900ae030802b011e002c0028007034a029c12e8094814f1a64213840d10620b2c10a844880c3023c005802b000a001c0d28699146500ae0028a8b0056023c15787468057023c0158993186a023c0058007118202dc0158993088a36ea015c08f081e002c00381a5011e002c4298e851182372436a86530da61afc213844502e6038c6b48091143a108443f8257005615dc1d48619098a0f8c09b80608147154c002409f89920c3c1b440958d32269a047c2bd000901e6259829e80ab02644aa405390be0914423402984da067c2608ac91cda05c200ec18b0017029c00284450052015467b80d500a600a406a8cf70016033c215840f05de28dc0478079073e042c048801d1469023e047832680ab00a400580cf19ee035402a8079073e042c04880951af2073451b4095801602061778a3480ab001401480d5010202ac210833b0736131438f814f02160bfc037816b02d2045c3b34029800a025401483470016033c215840f0136039c02a84490baa10ac36986d517da194c0ad8bfd1af20b54017819902fa03040bf4055834628d2014c005012a02ac00580cf014e0b140878c9f0736028c62a84f1146e10ac207802900aa1122014c0290e22357c51a4027804e14e42b187b317f2166c38885d109661da204ac00b012a0c340688005014e025406380cf001601e408280dd087e0e7c05080790b2e1d7457082c1013e147c292810902aa378c01285a10f52132c17d4109853e1b0473281d8820b059c1b840d19b0628aa063c0a7012a002c067842b081e001406382c5146e04e406e844b146a034432f85af143103763698bed01a30d546d689ec818f02540058005058a28d406782d90bce029c21584450afa15dc6138d91026e1c8457986c0812b002c04782ef01020014067800b0856052416089ba811f28641c78a128103029c067800b05de35b4215840f143228d450989bb071e112c36a865317e239ac5fe8bf904f6046429c83d5188e2d8202ac2d90da61b545f6871d02fe05f468780b90ab6145455580c717fd00a636e87688017033c0538005088a00a467b80d500aa014c00280a701aa33dc166840f001601e41cf84610216024404f81730ca20b0468481d080170bbc0028cf708560b04040800b04022a3c3ba89de80170014160842b0136039c0058d0913ba118c4e540818856294c53787ef14d90156002802901aa0284067805501560cec1cd842102161c7c0b4816b00de01cc0a781170049015600280d50142103c02a8079073e042c04881730ca22fb4226813703661b0202ac005046e10ac20780e7058a04240478a5f071e2932014c0cf022200a4002805507360cec0d180ab019e0b3421580810162))) (q (ReplayFast.packedGroup 6 0xe6c055818b0216035402c83b3012602842c7859902b205346168ab300090446160830d03160162087c38708fd009e062841900da2ff425b8653035e1a841608027013a3a9c398891d02f2059c3a8817481af0b0404e40c580da068a011c18502410006145852f0046162c00087070cee1fa204ec09d02b6229204ec11102a626ec04e80c5029e274c4ed860313be386c4d980d7139e043c41d813b04ba343c4c185151a3a04fa06bc117013900261d6841f00110276087883b02a626ec0aa8153013a043c06b8c2f13bd035e2f38148813b044404e89d302a626ec0dc89490382277c16289dd0286035c4e741c1813a274c05781108373043c41d815304c626ea04ec10f1076054c4dd82cd013a277c0dc8c3b1b6636b405c89b31306198c09f41b9821e20ec32f86531ad2272c6bb8110813b10bc087883b022210dc04e865f0ca635a44e581b9083a11620dcc65f0ca635a44e5839902210276087883b1bd221e2002c005013901b6002806c836700143fe41b1800a28c20d7c005052506ae0028c2883470014542419f800a29d20ccc00512e1060e002892c8303001452d4179800a29920bac0051405059e0028a8282c70014543415d800a29220a9c005031e2752074c0e917e5050e16c843101ee1c8432f8d9102fa15dc44040c5800a275421989bb029e276c304860313ba277c06b89cf08360eb46d080c481af10643d1810f107618d412e8d631a1e129c0a189b31bea16045fc8d5f0a8a035a08bc10f000a0eec4ea87a31076056c45281530c0210bc0ae89bb029e0b344ed86090c06277408b89df083218d40f78d630b0615fc5fc854f1a1d0576002842f13aa1e8c30686070c1e27744ef89db08320b642bc8cdb19ae1c8439286530cca19820a9c00502b622944ea841b07761e8c21983ad02a626ec306860713ba277c20c843105b22ffc6d0865f0ca21d340be4153800a0eb44ea843302b6229420d83bb05b60b340a789db0c12180c4ee89df083210c40a9415b800a06244ea415383de36843288da2829f043c00289bb13aa053c4ef85ff13ba20ec13288f902a634140aac25d1305054e00289bb059a27544d982c70f4a0aa435089d31d3e03dc4e7414f835626ec0a1883a829326ec4ef89db1076088c0a1c25d130638ac09fc26511f104ee41d84131ac504e609c866319a21e0209ccd1d0272072c0d78235199a123403a820e8273198c11781cb041603fe04480ff1d3504ce1678b0682570d0c1e64123891a333208fcbad16e62c2208ec41f0c121162043c1fb09bd02166238575070d01660028027145d00a60028179032e0ab409f88ec804f00140c6806d150a0014014818d00da02140c28a7513aa237c4698a030b2e009c21f8dbb15c2147c29287b30b9e320c23c84d30139009e002802713a900a6002818d00da2a14002818d13aa00140c68007004f3a9c532401d800a001c0c6806d150a29d44ea8a8714ca175420a842d0039001e002818d00da2a14002818d030a306c003808500da237c53a89d514b61854543811d1c3619343938a03149217b40138515067a25c412a8086800f00140c6806d150a00145438005030a016460d84170d1e044408f88f716720b7439482730d4214e401482911116001c4b5411f800a061460d88df04fe24b202cc005150e001402c811f14ea00140288a0280b3001460d8111024229d40028077139a01644d24121800a237a02cc42d0cf6070444d8bf917fa1a7c1398058823f00144e888a31c3626c2043c42d0bae1064076868f17da1c7473083d71b22343c2c183dd0d2e021c1024117914a277420c81ef1abd044600289d4810b0014042818d150502160028105010a06345424085821e02140c68185000a0abc604871b0d4e352c470877719ee2252087c005031a2752084c2cd0832352c3ed81d70d3d02160028105031a02145418005059e2d4c3bb8a78810b001416789d10f42275c4ec8579085a336c2c287210e4a194c332808508320b3c3308cd6803b048c1d58c4d0e221c6434b862d003a05d2082c005031a01b2074ce4f0fed038e295872281bf037c450853f1151037e2a0879e81bb0f4429c86cf17422f3a06cc6630f71034e0518a32819b034c0668bbf063a2ec2066c3211d7d032635c8d9081831b5c47440b7800a376a05ac0050285028e1318978813710d42024007800a253c476800712ed023e1678cda80cb00145174061800a12e2015c00510d10076208854906960d341e28528801700144d240078546119a002c2bf000a001c207842908921b4c38e80a3197226cc0328de1114a09e40324007800a002c4ef4005803a001c1778061000a0af40518d830da61c740478cb9081e1b54329817102322fc40028065088a026c7358bf9175214e442183d501820bfc0c88cc507fe0ec4015409b8146360c369871d011e32e4504408f800a0af420780a31b061b54329817102321b7c3538bf1084e00140328445011e2fe429c809b1ad202d4662812507fe0ec40c8802b8056054a05ac00b01ba24744fd409b801604ec42a408f801628ec48e8a0c80c3023c04d400780160bbc207800700c210a422486d30daa1b7c38e86530d4e028c73a8cb901d200147358647057a27a2003c2ef081e018421484490daa194c73a8065011e001c1678ba715ae085415685151a3a2492003c00505de) (q (ReplayFast.packedGroup 6 0x6c40068191018a003409081b100ca0b34004809d1d4e1ddc02c81790ea2059a011c0b5002d00366f08185002e002c0c3825d00c900260048121019202ec011800d02c5002603080088177018400b80c50e3a02ea064c061002e0324062402380c2005c0c58065018a06144e28121033e0b340118e3f026e36ac064cbed017703b4036c2c10331008e0308017018a10640c28121138a067c217818b00ca0b34036826d02ce186401183bb021207bc1588bf9030614e470481b50f0d02de43d89351246032449940b18a82150c536409b883a0cec04d4049809223d204bc4a9048d015604b805480931cdc0248eda8107106c298400189560002029ce9b0ee501362818806805f06240c38dfb001202dc032402b8c3e0d741824009831206140154005831a0012003c181022e063450c8017000e036404e400784da001c06f8180800f02740c0818d002e001c0588a5d0e6600bc02940078106296416d89f90542001c52e8009009a294a041c08314ba02c60c0801704c625940c482c5119a1de452f4083800e0a846ad89f880a7098c0038965055a04e448f4007822e28640c08007019500be162810e800f06040c78053013a060450c8007093627e4058811114a5001e50c8a6100a6027416782dd0d422fc46268a530d3e2fb42ea87df030210640998b390e52117c07b802f023609cc52c80070cfe062421680170106089c27288cd1bd202ea029c11700a6286208bc18f030104460c0876b0197297c162896504c6032a029c053002e036613182c112c902c650c80b103020444065c18d002d02c6058809d0196233406c88d314b102c60c082c90ace359c52c80b10e15044615082a7013a247c0988567165e043e131896481632fb40c08dad016103660c086c914be050c0578a60819706240c04009943227e452e80cb013a0b240c08777001206ac53088fd01610026164877714be06040c488cd06ae2cf4530800914b1032e4fc8a1914ba0aa4164818100a6062416188cd14be1ca43d285391ace0692058c1891199014e0c681808047063401182cd00da05e40d185c30f2a3a7c0ba809d0562060c06582c1001609540cc4023831a008a00bc0171032062401540178056063c058802b109e014c4378431002e21ac1578b530fb6084409e8867026e15dc0b7885e802f00ac00b886d0c12005c436805310de175c42782cd016200ac06c88470542119c43386c910be043c1628824821f0a84134822081b3005c436805310de213c06c885f058a1414412885b0fba097c0a38651103e20bc5f68e2481b3005c436805310de02c473a865117da0f5c05c82c501b206fa029c02b021e219c02980af10d5014e0878867109e0b34058802b0eee21b42ff8c6f0012014a087c02b109e0b34058810f10d61ddc1578b3d0f2a21b4423885f0bfe0b1441287b902c2367c42d410f805610dc058849b0c06211c57285770bed02c604e82c3016221b200bc017109d02c600b884f031e00aa00bc0b1059a0b6c00b85d900563a9c3bb885f10d6043c43784371a0e211c48e88d30d4203dc15940b18832027408b809d059a0b6c00b85d90056197c3508d4b025205f40bf80b9016221bc09d8621093621ac158881f05820362058c65f059a176400b86a1025205f409b872105b604442f580b10aee0a74423413b826e00ac63788470be602c2094c431085e21bc1598c6f108e348c0584017883200ac00b886f0c06181c435884f0e620274094865f0d4200b46a588470562207c4e28867085e0b9432141298056005c437860310d61064303884f0e62027408bc65317e235e42ee822d0582209200bc5d90056005c3078111821e217c753809d109e0b0441281bf0f721ffc7158846821f213c20c802b0286219c70d8847021e02746ff86510d3e1c440b88ce51a95043e015814310ce386c42389af1c160b041b98e2b0f71005e2f3886d083200ac308886b002e217c0a188670bde0aec0a94017998e1c445f8871d002e1adc423410b821601940d1860b02cd042e0858a330c1228d2085c60f0c1a2a2a06fc18f1431035642b899704ba284a060cb830ce902860cc80a103122232050c0a112da06640c6882501aa03044a840d5833236b432f86531ad2259470d88fb12f90306412895b059a066424d897d018225ec1618609013a099447780d50cbe194c73a8d6912ce14144b240d59b6630ec05c866312750306412895b083209746b1893b032e099447740a1831e0662039c565045101be1cc841d0d6633e2023cecd199100a62348e48804f107463f401d81be0302002c2c10316007402c806d0346019400582cb013a1ddc0b380050832061409080a1004e3a9c08c8179061a1d44037817502da1ce423d814d0a72011a00ec18b00da33dc06a8185000a087c09081a30302019404e816305b200743938ea7005205e435181a102e901be050855d00e6042a002c0a1000a01cc2ae806f02170534055c16b1a2901be00280ab022201bc239831681570444055839b021e1404677810a821f0284002855d00e604440558469021e1a2c184812907620e12087c00500de04441cd83131992040c555400582220b040c5805908720014189810b873615a428080ab021e0db2002c2c10736062c02c8439022201b42368473099200142888619036613645ee8bcb15be0c840ae40058582) (ReplayFast.packedGroup 6 0x106c1fd815907f20fbc229841d005601ac2ce818f01ea021c321406b800a063c20e82c10166049c0358075012b057400b406b80be009402dc0db0f71014e2198bed0fae0f5a021c0f7012a014c2bb80c50086039c186815d034a02ec0b7826513da0a5406b4053800a01ac021839d00b6039c0b4857100a607a418681a5018a05ba02dc05b016d01ae65980f680b7039c021830d034a016c05c80c501ee02ec0a98e29196603140358265146d016e002843500860e74073830d034a02e408e800500860e7407b8cb3018a02ec0b7826513da28dc51a81411a1a161c32f854d16a1014e1c680f901f6010c02980ef01be001420e8571098a026c55282f7016e03e407d80f700b61e0408a8aa281df0014029841d016e022402180e7018a03bc0568063004a0424089809a81df32440808ecd002a32ec0b6405381e60e34077805301fa03fc58d40fd81de03e45804053818a010c07380b701be3ab400c80891976014a077c0c501e603bc07b815301fa025403540fd84ca0aac4f640ef8086001406280f301ce03dc05d83c1061a06940b78265000e27b42918d0c81771cbc45e40b781ee15c4125405b83ce0a2448240438ae2010c05d80b500b62a841c4824d01ed0176622800480b702d405d8043000a0314073815d01ee01741268e1500b60b1416080b91be207e41c18d13012a00fc11a815b0d1233ec0f083d500d6173c2bb80b7013901761018e1300ba08d403e82c5007e311426140bb816a03dc1be816080d701ac43b88ff122e387c489406b926a241443d83571261010e06280b5012203bc05c8043071a039c00280fd1c6202cc04a806b06fe0ddc21a82c1049a0b146e68e7902de11a425e81a508ae114c04180bb0ae62e14498404381ce031407780fd02c638c46428043008a02540668e79018a07cc49a8beb10f503f605a80fd015a057207ec0e701de0014031816680d7099403588bd01fa28da0b7c935120a386c43d416782c6022401281330135058e01c8df081df039c0778039094503be05a80f702c202d4002816302ba03dc67a80f301de039c2d88167083a35dc16285710c222af42da816f0a6e03340f586f9094a32d45fa8ad30dd212020b7cba3079231fa0b3c01903b5058e05a8aaf01f603dc59081618ae218f2043c1cb1a8e021c2568d1c811710d4664808a81ef039c3cc80f682bb11d4132826112b5056e12683c9046902060408a2081cb03942e241559c7a11920a9c931016a0994519414f807e008a0a6c03f060a052620d848881ef244407b801680a30c7c028406b80d601420a3c39100a104fe18e8050827b0c6c028413b85d60142071c32100a1030621f809e8003078c000409796e60302009c01301c5015e02b8096815f02bc00241318b1e1d12090c4af09b5044613a809c8097012c0644085876e046a030c41d0009012e02580850652127425f871302222a84090830b026201840258121093a0c2c25f8713010a0ca40888aa1075e07941c482311bad04c61c0812988360012030c121093a012c18584bf0e2602141948111154206f464a8d4500c2321c21a8459031e04a41248eb9026211741e9412983ba0b0c62983890bf61842090c121192a018404d849d097e1c4c0948133822a044a094c49d097e1c4c04283290222133c0908c9505e60a040b683e9077211dc1618e4c824302141948111023608c4267411b81360012088c0e7009612fc034849d02220224012811b06ca373c1c083b7071209f208dc0e71909045e6c080048223127425f8713010a0ca4757410f886a001206fc0df154d042608a838081ef099412d898e819b033419b805081eb014426f80cc81db107c00240df81f603d457f40d985d2014206ac4210832194c5f88bff02e6357c201821a8197106429f8cc707561c5c38c86bb0c5a0efc0b982e7066501460288a13016b063c002405986760e6421a852b19660e2c0708d8880a3014406182db01a90146061805104c6005a028c963018a231c0028051058a02d407382db059a032c0d282c100b21a7c5f68dad13ea126c5258a4d0eee270a065c2c5058200140578a4b00b21a843298bf1019627045fc87ec80b3016404e40cb800a02bc52582cd05b636544fa832b005a359435080f7193e28fa028c051149d02d60288005016a063442c4059800a24743af8058816b33dc00b40599496126c4fa40518192098c4b180d70192030c06580c500a227d4463825d132e38ac605891880a33a9c02c800500a2247405a86a08197016406580c51191032e02c80c904ba266406589f51c56099448d40cb80b2030c00282db0542234c48e813d034a1a7c3578a428193030c00b405980b20012023c39900de12d40238d80818b062400240c3831a001205dc5cd0f3a174205aca47148203dc52640b18132001a02cc18d00b101b66ec8db280cb0fec55c4059858a303a011c30705da0c12006c1cb15661e02005ce75182614a2004c09d01622a2c2a48a6a800b02d400b8185018a1064011809d0362019400481750592001422f85ad045a01b2002c1b10242008c04e8065001a00240ba82a9054e059c0c180770a420164005825500090166062800902ea0b040cc80ed17da36b40cf8c931c4e1e2a011c1b100ca00240ba80c501860012006c163004606c40628065030a048400481750ffe001600281988013)))) (q (q (ReplayFast.packedGroup 6 0xec24c40a7803a029c01883b30f59029e05a8141003a0184084800b0c22143400e80c5018600c4528830d00b20552013c0611819007600e800b016a030c27880e9061a03ac0c1803d1912286c13383f6803b030c00b801d061a009a00ec00b003a0c340c1401d814e056c074801d00160c34644803b000e039e1668d691aca19445468d61140d029e07480eb001611ac053830d1706009c066816b000e062404c8b090466039a053c4c3061a02a200ec30d003a00c406280e9014e002c06183b306260f9c054850101ba206c131888e80630cec0308cb0803b0c3408c831501d203ac0058b83003a05a40668313015100765c180c50062002c061816d0306062400e815b11cd0076235801d036e28f4141411981d203ac005816b061a2e0c0c240eb82520eb41868ca481d3002c0a080e901d604a41d681670bc231e2075c69306be03b408440e9892a002c0a0806102b20cec2f08c9f0a6615ba053c031018a02d406184f11026230c0ad88c11ae6357c0ce88850e3222dc3168c9f05821e0a018c0c5016a22f42f3800b018a02d406184f1028200c42ec861102120564203846b0bba1c6438d862d0d4e005c05d86fd0272238c01680a68063030c00b82cf00160314472803111c635940688053855e035a018c0c5000e1424068402b8e3a343c28a80528017032405780c509e2063c018800b01a2239c6ba82cf058202c422f809d1d4e0a8446888b1098e00aa005c18f019213c407580310192098c0c784f1015e25f400580fd096e0b0408c80e903a9002e064803104c602bc4be818f09e2059c537800b01ad03ae6ba8d5f01d61cb2018c18f019202bc0a0811d018a02d42788191006211ac45e8d7302fa257a018c0af09e2050c64f803102fa22f2018c2c10061050e50f88b7028612dc160819a832303240c784f10339063e0a0811d016a28d40648141023a030c067826504c624cc4bd8141023a031447280af151e38ac5048d090d3e063648e80d683170eb40bf4189978a2f3409e8bb4830f010c00b4185819a060e25880a8830329540ce8a70811b0b040594005811a0012041c0830009053e0a7800482930524002414d829a00120bfcb490009022e045800480a7014c002415582aa001202cc0590009032e0658004808f011c002406580ca0012011c02300090126024800480df01bc002411d823a00120a1c143000905f62a8800482f3122c0024175878200120b9c54b000905c6146800482df0f7c0024167866a00120b1c49b000905865d9800482bf2f7c002415d97d200120adc985000905666bb800482a733e400241418866001209fc5ff000904be1d18004825b0e6400241158c120012089c6030009042622c800481fb115400240fb88a6001207cc451000903de08284c281e700141cc841d0a0618aa072c37b114d036e63680048153137c00084d8812f31440088ae2811b02340448c2a810733e412b8399067631142a585d30152016464580e505c501e6186803a80a30e74002403b805630fc00280c3031e1ee416280c3000a063c01d80f7002d00ee0028083031e030c3dc86d902b20014015808300f200ec1cc809701863674028816b02be114c0388ea505820094288834307d62e12041c0050056114c1cc80c31b3a05642d5803b031e10e41ec859d1a4204c4750831506f60dd42e6848f03ca13744fb820702da020c0128135068a0b0c160846a81372ac451a4083825a1e7416287b8805705646ac802a807b009c00b402b8106056400285ab0076063c06180db00ea00fc01e8039188a00ac04d8611012a08d43a586930425026e0ac85a90f1232cc379402b8106036c01f80050072311401d80c30872116420f802b013503be1c0804501dd036e0ac8079010605641bc80cc8107020c0ac83e70539020e0418005087205641f7859d0076030c22c802b1aee10e422c841f013714445ec859f004e2f22041c005087205641f7859d062a00ec22a809307d60c141a1802502be05ac033809a807700140a58315007600941a180828077001420d8159075a04bc01d816c80f3137c000807880a32b6c1f0805117a101e6033807909b1019e26f800109c1015e06c8bbc806f137c000851c804f051c003400181f2036c01384930922123424781df00022ee45f18b7d006e2d14334866d17ea18e402b837d1651015e0ef837b17c2015c5c88207180e2b72000c0db004e03e424784d50922124c1be837b0002081c00283a100431e9c00b400183be082c12880210e1e0f6c07e800116be2e5413b822b01ae24ea000c0f3000212a402b80fb038a019c1458b2c80032f945bf8b2b0002070c5f3828900ce2d52079c6710ce6307c37882b501e62dfa07ecb87163e2eec07986f700ad03ee254805703922c4a07cc0271749036e06d80271791039e1418008804f001422b84d5091e1234248849301b603e4002802716de2e745e2827701ad009e01380e701f6001c5e08bad01b2201207dc73707aa05ac36e820a81f3036c00280f908ae2e7207cc00509a603e404e82c306b103e6247849301b6001422b8b6f04ee2f1207ac457000903ce27182410952146a077caa1002d039e2ff8c7c81b7135406d80df800e051c06440018b72000206dc48d09220e3405bc0270009026e22b80cc810f2f440718bc880d72edc5e4813f15b500ae002818d000a) (q (ReplayFast.packedGroup 6 0xb6c068801b008900ce16785ed0e4e035a017c0c900fa238c0178a8d04ba269c0198039000e09940738e2b126100e616d8159058a1842019c0a3019100be061807d05b600cc0178a8a8067032403e82db0066001c3a482650a5624c468e80388067032408782db00c2000c19d8159126200cc12e85f1134e34746e8407d816a030c0648a33117a022c003807d146e02bc0b181a513da148c6d6407d8bce006c03e408b917a0184519812d02b205bc085817d146d00ae186802a80370454076801a810f04b40184045868e011203ec0c9146a28dc03e88bc8107055c064407d8c8203240ce8d690f9a28dc45e84f309ea194432d843105b21c7438d85ed0bd618fc5fc4045819235a432986a1017604e40c688b0807303246b486530d42034c0c68a06806703242ec861119661d22017c1790db1006e06d8020802b04bc0f2850105ea1e6a005c0c3025a00bc00a862700ba00e402f80c50016022c03e85b3039e0c5a00ac0c3025a056c030816f0306033465a86bd00fe00541f4801b07660c4c39d8501010500be061803d02a6011403f803300b20ed418a802f0ece1ee2039c10f018604b419d807f099201643634065821e04b419d8061196e14cc3c8401f821e030c097833b02a6046c01e8cab00ca14b400f8072802b0bdc00a4049825a012200dc3e70035004e00f801280ff018412b4055825a1c7a00bc0c300aa005a03bcbed0d3e197c37080d6809702ec68e86fc8057012c0154075924205b2035cbbf01ea2f42034ca0909f22542032c0c31c09013e48584c71211012e07a8020802b005400882ff1d6500fe061804b002d00be022814480430084061802f009e02d40008075193203942e885bb0db100be01f802f009f01dc010403f804200fc0b5806502b2053201fc12d0042000401f830708d2325a010c02100d6013c0438ada809f013c0a081670212018462c404f82b2025a010c37d01860082025c97d04c628da01ac0c30f71001624b804e800700d40ef8ba30006001455a4035800a077c03f81e103be01fc01e800509621c3419881f2800b077c0028ba303be00142b886f300d204b40878061007a1314246811b02120484656801d048604742e380350e4604940568558806b243c1c4876e800b077c025857100d204b40878061068e07fc001803d098a00e4061807d02d605a40028109053a1aa401a8b6103ea2e7a01ac1f103fa2dac5a38b31006a2dea001c0c30005012e025807f807a06ec02e400580c230cc1ea820d075e0ffc3cd8025092a00140278cb680ef0004387401b9b12006c685407580a21b72038c0b500b7030c0d240198186006418b8c5108d23b2406680ff0072022a02bc001019900ce019830280930cec0878298807b01840968c7e8067054c08d8045061211b4234828f077100be5e88bb7027a2f22011c10f02110026019802f0046178400480f901fa03d40668b83078e31e2019c0f5003900be01185e100be130c18b4023801203d40118469092e033402f8001062d008e00480f5004603345c186e50092004418b85e30985008e07a802f007a008c0008c98805f017c08180f7062e04142858ccd0f55008e3ac80090b9e03d4644818902d60f545358b3b077a2eb2004c0f901ea12c424680a9022a142c09184eb003a0a62001c03f00be0cb403e400180020c3401d80c3016a061a000c001001204b40014009800204b40008061028201c457a801d00ea02d4061809302a60f2c1da83e7004a173c06e80a501a6005a001c01d016e000600180f50012000403f85d0800305a40a080090262000c07d80f500ea01c405a80c30002081c26681e506823914012837d06f601fc072840109de1734048810709e214e427f8ab1019e026a004c07b0306030c004807500e202d402d8025058a00ba004c033000603d40b5807b00ea008c0c580c30a22001c03b84f1011a00244358057030102360b5807b00ea008c0c580330a22000c06e807f81f60dd41f5407782d601ec03a8023031600cc288800301f601ec03a816b004601c405a80c302820dec02d8025068a0dd4189802f080a0ecc24f81e480b705a4055403380ea01c405a80c3024e0094160802f8166016a001c0c3002e05ac03d80750046062c003807b068e272403b807503be00740a3802f0412081c5b78193006604ec06c80a7043e08d40d48ead1d3603fc046866900fe092c09a80bd16322cd40b48003169502f65908b89167609d411f8980814f01ec00e8077068e2724059834e80670d1c5cb803301322c12019cbaf16de08ac0c98ead1d3603fc046807f163a04d459b8033034e05a43348003169900be03d8347139200741a7807b014e0d1c4e480e9005e0e2405e807b028e2eb205ec077068e02cc10f8e9b00fe3ab403d814700ea077c09d80d911a22c8405e80bf01d62e240ca84a5038e19c460f856b03522dbc0d68135167604343b040eb9d5a080c5ce808d16de04d40888b3a81d301ec0a38bbe814f01ec0a080e900f6051c03b83471d36029a074c147068e0d0c1c580ff014f02645844031828200c40b5830d0306033418a812b0ee100c618683ad02fe327c0618129029e03bc0a4401d82820074074800b075a0d6c76e400b803a002c01883b306260132005c141003a0184084800b016a030c30880a7091a125c28380cd00621c7c186805903da) (ReplayFast.packedGroup 5 0x329c14b806501b9005605880b5002a00ac0ac8611006e01bc08b852b006900de0588015016a00ac0ac8611012a02c403f83a900a2007404b842f191a0cec030817700f603344878117008a02e40448101196601dc03a8577026e0f94361817a802b0c3400680b5012e10bc00a892f006d005604b80b5002a054c006842f006f00dc3d2802517da00e401a809505ca254201bc007146a02bc05440158162174c235815900ba1844196807f02660ee2007c00f016a0b1400a800700da196c38d800d146a302406b401981be00645844031816200c2012c65100da001a00ac00d00a60b340468006801f056405a82c50162184400a800b001e00942958059022e009e01380e10b4d0096058800d002a18440058087001e05dc012805d006e045c0248063014636241e380dc806f002c030805501261f3a012c0b1001e0cec09680ad014a0114012803700be033417e8072802b0c34058800d058a18440608099009e006c3d28015019602044ce8d0513f9005600d807f135214ac659833d0a6a0c3c00a404f809e027c0068a250f2a0b044de404f801a10bc001812d068e057c34180cb17da013c0488dad131629a44f440b18b6a0036062800c815f001c127895a8097012c0644027821e009a04ac0c30129020604080c8815702c406440478186011a054c19d0191027e087809e80df030c03740a781a20322051c10f02a1028675780c88137099406440998186180204bc0c30565024e08784c8812337a4064408d9aca0322045c0c31d99020e55480c880fb37940644077821e3742036cd6901910116061810f1955010e0618d9c8073098c064403381320322017c10f071500ae06180b2804303c4064401b84ba0322006c07d005e003407a80510041003606180c9001a0b6c00d8113015e058c0ba8159034a001c6b4825d0ca22db44c3401b821e0474006801b005600cc0038003126a05f449940338066032416d80431bfe199a019c0c904ca24d200dc00d008a00e4003801b01060324003843104ba00cc3c780c7033a18d432d84f309ea129c38d86370a5e2fe2022c6ff019100e60be80828057043c064811d001a00ac01c804502fa098c4be40458192098c4bd4039821e00ac08e800d008a2a3c0ae8e2b0d3e282401c8d4a808b00ac006817d01860b3416d816100ee00e45058d5b00da0692015c10f0192047400682cd000e006c09c802b1416359401cc2a101ad00ae00380c9039a35a200dc0c9001a098c064897d014235a40158650801b043c064801b025a0474472800310f605c413186a1111a097444b82c1013a247475388b111a2052c006866280370324003825d112e))) (q (q (ReplayFast.packedGroup 4 0x240ad88e501aa1a84016801b1162225c0a5833b00b214ac013802e801302c405a8001117a001630882c5014d000e05a8c9f001500060078003001a002405a800100b6001405c8e2900c2011c0968063062e00a40ad803e800b0184023811719920044045805d02e6024c0024001816200340ac833b025a0184018800b03061844000803b003a015c0a9806f07d60c8c16180150026027456c8543144227f447e8a6e802b00345e3806b0b6e2f12009c02101c62c92004c0b5002a002416680b1001a002400b813f006a025401c80ab002632cc003897b0536019c05482a9090601a200bcc2f0069002600b80df00562c4409f8009008602bc5854015801a00d404a803f002a009401c83570e3a074a00ac00d002e286420b801f1daa364402d857b0029007e19c8720802b00ec4f64003861a003c00a8003016a00ac028815b003e00fc006805b010638a2001c0b50006007e03d8094800700d40ac8015003e178427e805102b600dc050800d00a20074038800301720384714893506d602143c082f7094201741b18041007a072c105403d82ee05940b64037802a007c0798051006e045c187804d010a1e0417b80cc806f1e440428051019a0c441c482f706ce134200fc00d016205dc0ac801501e601440ad806f007a045c186801f0236) (ReplayFast.packedGroup 3 0xaa414d400380120c340014009800202d4006800b00120144007857b0af2016c01d88b0801302d4004801300b5002600680010012002e00080b5117a003c006800100161454008869f0d421c74329808f00da2364003812d00270c340024011801a02d4000802d009622c2005c00d0002004401c800f1d32002a008c011059e003a008c0010d3e1c742f488e6801f000447340098af2239a002c005001200c4003803300310026000800501be031446880070066036408f4005816202d400080c500c2008c45e8005001a0004062800911a2056c472853f1d4e01f4005c5cb0139002605a800d0002018401180c5117a)) (q (ReplayFast.packedGroup 1 0x140ad88e50d06032c468400780020024003806d0ca61a8400588b10036026c44b8a6910f5002e016800c8007000400680790006001c45880330592) (ReplayFast.packedGroup 0 0x31400080b5117a02d400680010006016c0048007025a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22281 : (runProg 6 (evenMask 217) (s22281,get4 s22281 0) p22281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h44 h56 h64 h76 h80 h92 h94 h99 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s22281 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4706,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1009,(R (R Z5694 u56 56) u120 120),Z1009,Z1009⟩,(R u109 Z2319 109),Z3294⟩,⟨⟨(R u1 Z195 1),Z5207,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u94 Z1350 94),(R (R Z5859 u56 56) u120 120),(R u94 Z1350 94),(R u94 Z1350 94)⟩,(R u49 Z2523 49),Z3559⟩,⟨⟨(R u80 Z381 80),Z5356,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1757,(R (R (R Z6985 u44 44) u92 92) u108 108),Z1757,Z1757⟩,Z2770,Z3850⟩,⟨⟨(R u80 Z755 80),Z5514,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z7580 u92 92),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,Z3012,(R (R Z4354 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4802,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1096 24),(R (R Z5734 u56 56) u120 120),(R u24 Z1096 24),(R u24 Z1096 24)⟩,(R u109 Z2360 109),Z3321⟩,⟨⟨Z276,Z5240,Z276,Z276⟩,⟨Z1414,Z6713,Z1414,Z1414⟩,Z2575,Z3615⟩,⟨⟨(R u14 Z477 14),Z5398,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1837,(R (R Z7145 u44 44) u108 108),Z1837,Z1837⟩,Z2828,Z3882⟩,⟨⟨Z894,Z5571,Z894,Z894⟩,⟨(R u103 Z2065 103),(R (R (R Z7715 u44 44) u92 92) u108 108),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3038,Z4449⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4837,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1155 24),(R (R Z5770 u56 56) u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u109 (R u103 Z2423 103) 109),Z3395⟩,⟨⟨Z314,Z5266,Z314,Z314⟩,⟨(R u94 (R u93 Z1531 93) 94),Z6812,(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,(R Z2650 u56 56),Z3718⟩,⟨⟨Z531,Z5431,Z531,Z531⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7309 u92 92),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2959,(R (R Z4033 u56 56) u120 120)⟩,⟨⟨Z936,Z5610,Z936,Z936⟩,⟨(R Z2158 u44 44),(R (R Z7798 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3079,Z4511⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1213 24),(R (R Z5813 u56 56) u120 120),(R u24 Z1213 24),(R u24 Z1213 24)⟩,(R u49 Z2496 49),Z3463⟩,⟨⟨(R u103 Z345 103),Z5306,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6883 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2680 u120 120),Z3769⟩,⟨⟨Z555,Z5464,Z555,Z555⟩,⟨Z1963,(R (R (R Z7515 u44 44) u92 92) u108 108),Z1963,Z1963⟩,Z2985,Z4262⟩,⟨⟨(R u24 Z990 24),Z5651,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z2211 u35 35) u44 44),(R Z7845 u64 64),(R (R Z2211 u35 35) u44 44),(R (R Z2211 u35 35) u44 44)⟩,Z3195,(R (R Z4606 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4715 u56 56) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1031,(R (R Z5703 u56 56) u120 120),Z1031,Z1031⟩,(R u45 Z2330 45),Z3302⟩,⟨⟨(R u65 Z221 65),Z5215,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1368,Z5866,Z1368,Z1368⟩,(R u49 Z2531 49),Z3570⟩,⟨⟨(R u80 Z397 80),Z5364,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1762 u97 97),(R (R Z7009 u44 44) u108 108),(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2780,Z3860⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5532,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u103 (R u99 Z2022 99) 103),(R (R Z7605 u44 44) u108 108),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,Z3021,Z4374⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4811,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1107 24),Z5738,(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u45 Z2385 45),Z3331⟩,⟨⟨Z286,Z5245,Z286,Z286⟩,⟨Z1420,Z6723,Z1420,Z1420⟩,(R u49 Z2588 49),Z3620⟩,⟨⟨(R u76 Z489 76),Z5403,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u99 Z1845 99),(R Z7166 u64 64),(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u103 Z2832 103),Z3986⟩,⟨⟨Z906,(R (R Z5582 u56 56) u120 120),Z906,Z906⟩,⟨Z2083,(R (R Z7731 u64 64) u92 92),Z2083,Z2083⟩,Z3044,Z4470⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4848,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,(R (R Z5779 u56 56) u120 120),Z1193,Z1193⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3422⟩,⟨⟨(R Z325 u39 39),Z5275,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u29 Z1554 29),(R Z6834 u92 92),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R Z2654 u56 56),Z3733⟩,⟨⟨(R u76 Z539 76),(R (R Z5439 u56 56) u120 120),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1928,Z7318,Z1928,Z1928⟩,Z2965,Z4043⟩,⟨⟨Z960,Z5616,Z960,Z960⟩,⟨Z2171,(R (R (R Z7802 u44 44) u64 64) u108 108),Z2171,Z2171⟩,(R Z3099 u108 108),Z4530⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z4894 u56 56) u120 120),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u29 Z1255 29),Z5845,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2506 113),Z3488⟩,⟨⟨Z354,Z5310,Z354,Z354⟩,⟨Z1723,Z6909,Z1723,Z1723⟩,(R u113 Z2708 113),Z3793⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5493,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1971,(R (R Z7524 u44 44) u108 108),Z1971,Z1971⟩,Z2989,Z4269⟩,⟨⟨(R u24 Z995 24),Z5656,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u99 Z2230 99),(R Z7852 u64 64),(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R Z3233 u64 64),(R (R Z4658 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4771,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1039 u92 92),Z5710,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u45 Z2335 45),(R Z3312 u120 120)⟩,⟨⟨Z247,Z5220,Z247,Z247⟩,⟨Z1381,(R (R Z6003 u44 44) u108 108),Z1381,Z1381⟩,(R u113 Z2551 113),Z3582⟩,⟨⟨(R u1 Z420 1),(R (R Z5369 u56 56) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u103 (R u99 Z1798 99) 103),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,(R Z2784 u120 120),Z3873⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z5539,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z2043,(R Z7626 u64 64),Z2043,Z2043⟩,Z3029,(R (R Z4406 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 Z1139 94),Z5744,(R u94 Z1139 94),(R u94 Z1139 94)⟩,(R u45 Z2398 45),Z3341⟩,⟨⟨(R Z295 u78 78),(R (R Z5254 u56 56) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1431,Z6793,Z1431,Z1431⟩,(R u113 (R u99 Z2604 99) 113),Z3656⟩,⟨⟨(R u76 Z501 76),(R (R Z5412 u56 56) u120 120),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u99 Z1854 99),Z7209,(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R u113 Z2921 113),Z4002⟩,⟨⟨Z922,Z5593,Z922,Z922⟩,⟨(R u109 Z2116 109),(R (R Z7748 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3049,Z4487⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4856,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1199 u88 88) u95 95),Z5788,(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,(R u80 Z2471 80),Z3451⟩,⟨⟨(R u103 Z333 103),(R (R Z5294 u56 56) u120 120),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u29 Z1565 29),Z6857,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2668,Z3756⟩,⟨⟨(R u76 Z544 76),(R (R Z5450 u56 56) u120 120),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1937,Z7375,Z1937,Z1937⟩,Z2971,Z4206⟩,⟨⟨Z970,Z5638,Z970,Z970⟩,⟨(R Z2184 u108 108),(R (R (R Z7822 u44 44) u64 64) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R (R Z3103 u92 92) u108 108),(R (R Z4539 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4901,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1311,Z5850,Z1311,Z1311⟩,(R u113 Z2511 113),Z3500⟩,⟨⟨Z360,Z5325,Z360,Z360⟩,⟨Z1737,Z6946,Z1737,Z1737⟩,Z2734,Z3821⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R Z5499 u56 56) u120 120),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨Z1975,(R (R Z7546 u44 44) u108 108),Z1975,Z1975⟩,Z2995,(R (R Z4298 u56 56) u120 120)⟩,⟨⟨(R u24 Z1000 24),Z5661,(R u24 Z1000 24),(R u24 Z1000 24)⟩,(R u45 Z2297 45),Z3242,(R (R Z4677 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4780 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1050 29),(R (R Z5721 u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R u45 (R u14 Z2339 14) 45),(R Z3316 u120 120)⟩,⟨⟨(R u14 Z262 14),Z5233,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R (R (R Z1407 u89 89) u92 92) u95 95),(R (R Z6543 u44 44) u108 108),(R (R (R Z1407 u89 89) u92 92) u95 95),(R (R (R Z1407 u89 89) u92 92) u95 95)⟩,(R u113 Z2555 113),Z3595⟩,⟨⟨Z459,(R (R Z5378 u56 56) u120 120),Z459,Z459⟩,⟨Z1818,(R Z7120 u92 92),Z1818,Z1818⟩,Z2805,Z3878⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5549,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z2058 103),(R (R (R Z7690 u44 44) u92 92) u108 108),(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3033,Z4427⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4831,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1149 24),Z5750,(R u24 Z1149 24),(R u24 Z1149 24)⟩,(R u109 (R u103 Z2419 103) 109),Z3357⟩,⟨⟨Z300,Z5261,Z300,Z300⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u30 30),Z6801,(R (R u29 (R Z1483 u13 13) 29) u30 30),(R (R u29 (R Z1483 u13 13) 29) u30 30)⟩,(R u113 Z2614 113),Z3708⟩,⟨⟨Z524,Z5424,Z524,Z524⟩,⟨(R Z1894 u39 39),(R (R Z7250 u44 44) u108 108),(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2946,Z4014⟩,⟨⟨Z930,Z5603,Z930,Z930⟩,⟨(R Z2133 u97 97),(R Z7762 u64 64),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3056,(R (R Z4499 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4867,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1206 24),(R (R Z5803 u56 56) u120 120),(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R Z2482 u108 108),Z3456⟩,⟨⟨(R u103 Z341 103),(R (R Z5299 u56 56) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1569 29),(R (R Z6866 u44 44) u108 108),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R Z2675 u120 120),Z3761⟩,⟨⟨(R u76 Z548 76),Z5459,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1951,(R (R Z7494 u44 44) u108 108),Z1951,Z1951⟩,Z2978,(R (R Z4239 u56 56) u120 120)⟩,⟨⟨Z985,Z5645,Z985,Z985⟩,⟨(R Z2188 u108 108),(R (R (R Z7831 u44 44) u64 64) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3158,Z4550⟩⟩,⟨⟨⟨(R u76 Z185 76),Z5202,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1323,Z5855,Z1323,Z1323⟩,(R u113 Z2517 113),Z3524⟩,⟨⟨(R u24 Z369 24),(R (R Z5348 u56 56) u120 120),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1753,(R Z6958 u64 64),Z1753,Z1753⟩,Z2754,Z3830⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z5503 u56 56) u120 120),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u103 (R u99 Z2008 99) 103),(R (R (R Z7551 u44 44) u64 64) u108 108),(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,Z3005,Z4326⟩,⟨⟨Z1004,(R (R Z5676 u56 56) u120 120),Z1004,Z1004⟩,(R u109 Z2313 109),(R (R Z3261 u95 95) u125 125),Z4691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4710 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1018,(R (R Z5698 u56 56) u120 120),Z1018,Z1018⟩,(R u109 Z2322 109),Z3296⟩,⟨⟨(R u1 Z200 1),Z5209,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1357 u89 89) u92 92),(R (R Z5863 u56 56) u120 120),(R (R Z1357 u89 89) u92 92),(R (R Z1357 u89 89) u92 92)⟩,(R u49 Z2525 49),Z3560⟩,⟨⟨(R u80 Z384 80),Z5358,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1759 u97 97),(R Z6987 u92 92),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2777,Z3852⟩,⟨⟨(R (R Z776 u77 77) u95 95),(R (R Z5517 u56 56) u120 120),(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨(R u103 Z2019 103),(R Z7582 u92 92),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z3016,(R (R Z4355 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4806,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1098 24),Z5735,(R u24 Z1098 24),(R u24 Z1098 24)⟩,(R u109 Z2361 109),Z3323⟩,⟨⟨Z277,Z5242,Z277,Z277⟩,⟨Z1415,Z6715,Z1415,Z1415⟩,(R u49 Z2576 49),Z3616⟩,⟨⟨(R u14 Z478 14),(R (R Z5399 u56 56) u120 120),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R Z1840 u35 35) u44 44),Z7146,(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,(R u103 Z2829 103),Z3883⟩,⟨⟨Z900,(R (R Z5573 u56 56) u120 120),Z900,Z900⟩,⟨Z2067,(R (R (R Z7716 u44 44) u92 92) u108 108),Z2067,Z2067⟩,Z3041,(R (R Z4453 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4838,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1158 24),Z5772,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u109 Z2424 109),Z3413⟩,⟨⟨Z317,Z5267,Z317,Z317⟩,⟨(R u94 (R u93 Z1533 93) 94),Z6813,(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,(R Z2651 u56 56),Z3719⟩,⟨⟨(R Z535 u12 12),Z5432,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7310,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2962,(R (R Z4034 u56 56) u120 120)⟩,⟨⟨Z957,(R (R Z5613 u56 56) u120 120),Z957,Z957⟩,⟨(R Z2159 u44 44),(R (R Z7799 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3080,Z4519⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4887,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u24 Z1215 24),(R (R Z5839 u56 56) u120 120),(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R u49 Z2497 49),Z3464⟩,⟨⟨(R u103 Z346 103),(R (R Z5307 u56 56) u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6887,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2682 49),Z3771⟩,⟨⟨Z557,(R (R Z5469 u56 56) u120 120),Z557,Z557⟩,⟨Z1967,(R Z7516 u92 92),Z1967,Z1967⟩,Z2986,Z4263⟩,⟨⟨Z991,Z5652,Z991,Z991⟩,⟨(R Z2212 u44 44),(R Z7847 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u94 Z3199 94),(R (R Z4607 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4717 u56 56) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5704 u56 56) u120 120),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R u45 Z2331 45),Z3303⟩,⟨⟨(R u65 Z227 65),Z5217,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1369,(R (R Z5869 u56 56) u120 120),Z1369,Z1369⟩,(R u49 Z2532 49),Z3572⟩,⟨⟨(R Z402 u88 88),Z5366,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1763 u97 97),Z7011,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R Z2781 u120 120),Z3861⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5535,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u103 Z2027 103),(R Z7611 u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z3023,Z4378⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4812,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1108 24),(R (R Z5739 u56 56) u120 120),(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u45 Z2386 45),Z3333⟩,⟨⟨Z289,Z5246,Z289,Z289⟩,⟨Z1422,(R Z6730 u64 64),Z1422,Z1422⟩,(R u49 Z2590 49),Z3633⟩,⟨⟨Z495,(R (R Z5404 u56 56) u120 120),Z495,Z495⟩,⟨(R u99 Z1847 99),(R Z7169 u64 64),(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u103 Z2833 103),Z3990⟩,⟨⟨Z907,(R (R Z5583 u56 56) u120 120),Z907,Z907⟩,⟨(R u45 Z2084 45),(R (R Z7732 u64 64) u92 92),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3045,Z4471⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4850,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R Z5783 u56 56) u120 120),(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R (R Z1195 u85 85) u88 88) u95 95)⟩,(R (R Z2459 u16 16) u64 64),Z3424⟩,⟨⟨Z329,Z5279,Z329,Z329⟩,⟨(R u29 Z1555 29),(R (R Z6841 u44 44) u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2662,Z3735⟩,⟨⟨(R u76 Z541 76),Z5442,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1931,(R Z7345 u92 92),Z1931,Z1931⟩,Z2967,Z4047⟩,⟨⟨Z967,(R (R Z5621 u56 56) u120 120),Z967,Z967⟩,⟨Z2179,(R Z7816 u64 64),Z2179,Z2179⟩,(R Z3100 u92 92),Z4531⟩⟩,⟨⟨⟨Z160,(R (R Z4898 u56 56) u120 120),Z160,Z160⟩,⟨Z1278,(R (R Z5847 u56 56) u120 120),Z1278,Z1278⟩,(R u113 Z2507 113),Z3489⟩,⟨⟨(R u24 Z356 24),Z5312,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1725,Z6912,Z1725,Z1725⟩,(R u113 Z2713 113),Z3794⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5494,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1972,Z7525,Z1972,Z1972⟩,Z2991,Z4270⟩,⟨⟨(R u24 Z996 24),Z5658,(R u24 Z996 24),(R u24 Z996 24)⟩,(R u99 Z2232 99),(R Z3234 u64 64),(R (R Z4659 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5713 u56 56) u120 120),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R u45 (R u14 Z2336 14) 45),Z3313⟩,⟨⟨(R u14 Z249 14),Z5221,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1382,Z6007,Z1382,Z1382⟩,(R u113 Z2552 113),Z3585⟩,⟨⟨(R u65 Z441 65),Z5370,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u103 (R u99 Z1808 99) 103),(R Z7067 u64 64),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,(R Z2786 u120 120),Z3874⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5540,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2045,(R Z7629 u64 64),Z2045,Z2045⟩,Z3030,(R (R Z4407 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4825,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1140,(R (R Z5747 u56 56) u120 120),Z1140,Z1140⟩,(R u109 Z2409 109),Z3351⟩,⟨⟨(R Z297 u78 78),Z5256,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1437 u12 12),(R Z6795 u92 92),(R Z1437 u12 12),(R Z1437 u12 12)⟩,(R u113 Z2605 113),Z3665⟩,⟨⟨Z505,(R (R Z5413 u56 56) u120 120),Z505,Z505⟩,⟨Z1856,(R Z7238 u92 92),Z1856,Z1856⟩,(R u113 Z2927 113),Z4003⟩,⟨⟨Z923,(R (R Z5594 u56 56) u120 120),Z923,Z923⟩,⟨(R u109 Z2121 109),(R (R Z7749 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3050,Z4490⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4857,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1200 u85 85) u95 95),(R (R Z5798 u56 56) u120 120),(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,(R u80 Z2476 80),Z3452⟩,⟨⟨Z334,Z5295,Z334,Z334⟩,⟨(R u29 Z1566 29),Z6858,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2669,Z3758⟩,⟨⟨(R u76 Z545 76),Z5452,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1940,(R (R (R Z7382 u44 44) u64 64) u108 108),Z1940,Z1940⟩,Z2973,Z4210⟩,⟨⟨Z971,(R (R Z5639 u56 56) u120 120),Z971,Z971⟩,⟨(R Z2185 u108 108),(R (R (R Z7826 u44 44) u64 64) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R Z3104 u92 92) u108 108),Z4543⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4903,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1317,Z5852,Z1317,Z1317⟩,(R u113 Z2512 113),Z3501⟩,⟨⟨(R u24 Z363 24),(R (R Z5336 u56 56) u120 120),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1749,(R Z6948 u92 92),Z1749,Z1749⟩,Z2742,Z3823⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),Z5500,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨Z1976,(R (R Z7548 u44 44) u108 108),Z1976,Z1976⟩,Z2997,Z4303⟩,⟨⟨(R u24 Z1001 24),Z5662,(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R u45 Z2298 45),(R Z3258 u125 125),(R (R Z4679 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4781,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1051 29),Z5722,(R u29 Z1051 29),(R u29 Z1051 29)⟩,(R u109 Z2356 109),Z3317⟩,⟨⟨(R u14 Z264 14),Z5234,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R (R (R Z1408 u89 89) u92 92) u95 95),(R (R Z6603 u44 44) u108 108),(R (R (R Z1408 u89 89) u92 92) u95 95),(R (R (R Z1408 u89 89) u92 92) u95 95)⟩,(R u113 Z2556 113),Z3596⟩,⟨⟨(R u14 Z465 14),Z5380,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1830,(R (R (R Z7121 u44 44) u92 92) u108 108),Z1830,Z1830⟩,(R (R Z2810 u39 39) u56 56),Z3879⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5555 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z2060 103),(R (R Z7696 u64 64) u92 92),(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z3034,Z4431⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4834 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1151 24),Z5752,(R u24 Z1151 24),(R u24 Z1151 24)⟩,(R u109 Z2420 109),Z3372⟩,⟨⟨Z302,Z5263,Z302,Z302⟩,⟨(R u94 (R u93 Z1527 93) 94),(R Z6807 u92 92),(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,(R u113 (R u99 Z2615 99) 113),Z3710⟩,⟨⟨Z525,(R (R Z5427 u56 56) u120 120),Z525,Z525⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z7265 u44 44) u108 108),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2952,Z4022⟩,⟨⟨Z932,(R (R Z5604 u56 56) u120 120),Z932,Z932⟩,⟨Z2136,(R Z7765 u64 64),Z2136,Z2136⟩,Z3061,Z4503⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4872 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1207 24),(R (R Z5807 u56 56) u120 120),(R u24 Z1207 24),(R u24 Z1207 24)⟩,(R u49 Z2490 49),Z3458⟩,⟨⟨(R u103 Z342 103),Z5300,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1606,(R (R (R Z6868 u44 44) u64 64) u108 108),Z1606,Z1606⟩,(R Z2676 u120 120),Z3762⟩,⟨⟨Z550,(R (R Z5460 u56 56) u120 120),Z550,Z550⟩,⟨Z1956,Z7495,Z1956,Z1956⟩,Z2982,Z4250⟩,⟨⟨Z986,(R (R Z5647 u56 56) u120 120),Z986,Z986⟩,⟨Z2189,(R (R (R Z7832 u44 44) u64 64) u108 108),Z2189,Z2189⟩,(R (R Z3181 u30 30) u64 64),(R (R Z4574 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R Z5204 u56 56) u120 120),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1327,Z5856,Z1327,Z1327⟩,(R u113 Z2519 113),Z3525⟩,⟨⟨(R u24 Z372 24),Z5350,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1754,Z6963,Z1754,Z1754⟩,(R Z2757 u56 56),Z3843⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5504 u56 56) u120 120),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u103 (R u99 Z2009 99) 103),Z7554,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,Z3006,Z4341⟩,⟨⟨(R u24 Z1006 24),Z5679,(R u24 Z1006 24),(R u24 Z1006 24)⟩,(R u109 Z2314 109),(R (R Z3263 u95 95) u125 125),(R (R Z4693 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4711 u56 56) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1019,Z5699,Z1019,Z1019⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3297⟩,⟨⟨(R u1 Z206 1),Z5211,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1360,(R (R Z5864 u56 56) u120 120),Z1360,Z1360⟩,(R u49 Z2527 49),Z3564⟩,⟨⟨(R u80 Z390 80),(R (R Z5359 u56 56) u120 120),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1760 u97 97),Z6993,(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2778,Z3854⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5521,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u103 (R u99 Z2020 99) 103),(R Z7583 u92 92),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,Z3017,Z4361⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4809 u56 56) u120 120),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u24 Z1099 24),Z5736,(R u24 Z1099 24),(R u24 Z1099 24)⟩,(R u109 Z2363 109),Z3325⟩,⟨⟨Z283,(R (R Z5243 u56 56) u120 120),Z283,Z283⟩,⟨Z1417,Z6718,Z1417,Z1417⟩,(R u49 Z2579 49),Z3618⟩,⟨⟨(R Z483 u12 12),Z5401,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1842 u35 35) u44 44),(R (R Z7152 u44 44) u108 108),(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,(R u103 Z2830 103),Z3885⟩,⟨⟨Z901,(R (R Z5577 u56 56) u120 120),Z901,Z901⟩,⟨Z2069,(R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108),Z2069,Z2069⟩,Z3042,(R (R Z4454 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4842,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1160,Z5773,Z1160,Z1160⟩,Z2435,Z3417⟩,⟨⟨(R Z323 u39 39),Z5270,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u94 (R u93 Z1535 93) 94),(R Z6831 u92 92),(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,Z2652,Z3722⟩,⟨⟨(R Z536 u12 12),Z5436,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u109 Z1917 109),(R (R Z7313 u44 44) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2963,(R (R Z4035 u56 56) u120 120)⟩,⟨⟨Z958,Z5614,Z958,Z958⟩,⟨Z2161,(R (R Z7800 u44 44) u108 108),Z2161,Z2161⟩,Z3083,Z4526⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4888,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1218 24),(R (R Z5843 u56 56) u120 120),(R u24 Z1218 24),(R u24 Z1218 24)⟩,(R u49 Z2502 49),Z3465⟩,⟨⟨Z347,(R (R Z5308 u56 56) u120 120),Z347,Z347⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6893,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2688 49),Z3773⟩,⟨⟨Z564,(R (R Z5477 u56 56) u120 120),Z564,Z564⟩,⟨Z1968,(R Z7517 u92 92),Z1968,Z1968⟩,Z2987,Z4266⟩,⟨⟨Z992,Z5653,Z992,Z992⟩,⟨(R Z2215 u35 35),(R Z7850 u64 64),(R Z2215 u35 35),(R Z2215 u35 35)⟩,(R Z3205 u125 125),Z4651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4719 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5707,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u45 Z2332 45),Z3306⟩,⟨⟨(R u65 Z233 65),(R (R Z5218 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1370,(R (R Z5870 u56 56) u120 120),Z1370,Z1370⟩,(R u113 Z2549 113),Z3575⟩,⟨⟨(R u1 Z408 1),Z5367,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z7015 u64 64),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,(R Z2782 u120 120),Z3866⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5536,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z2030,(R (R Z7612 u44 44) u108 108),Z2030,Z2030⟩,Z3026,Z4381⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4819,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1111 24),Z5741,(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R u45 Z2394 45),Z3337⟩,⟨⟨Z292,Z5252,Z292,Z292⟩,⟨Z1424,Z6740,Z1424,Z1424⟩,(R u113 Z2602 113),Z3637⟩,⟨⟨(R u76 Z499 76),(R (R Z5408 u56 56) u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u99 Z1848 99),(R Z7172 u64 64),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R Z2835 u120 120),Z3998⟩,⟨⟨Z920,Z5586,Z920,Z920⟩,⟨(R u109 Z2110 109),(R (R Z7741 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3046,Z4479⟩⟩,⟨⟨⟨Z87,Z4852,Z87,Z87⟩,⟨(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R Z5784 u56 56) u120 120),(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R (R Z1196 u85 85) u88 88) u95 95)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3427⟩,⟨⟨(R u103 Z330 103),(R (R Z5281 u56 56) u120 120),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1556 29),(R Z6847 u64 64),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2663,Z3738⟩,⟨⟨(R u76 Z542 76),Z5447,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1934,Z7354,Z1934,Z1934⟩,Z2968,Z4190⟩,⟨⟨Z968,Z5633,Z968,Z968⟩,⟨Z2180,(R (R Z7820 u44 44) u108 108),Z2180,Z2180⟩,(R (R Z3101 u92 92) u108 108),(R (R Z4537 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4899 u56 56) u120 120),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1307,(R (R Z5848 u56 56) u120 120),Z1307,Z1307⟩,(R u113 Z2508 113),Z3495⟩,⟨⟨Z357,Z5322,Z357,Z357⟩,⟨Z1727,Z6924,Z1727,Z1727⟩,(R u113 Z2719 113),Z3813⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z5495 u56 56) u120 120),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1973,(R Z7530 u64 64),Z1973,Z1973⟩,Z2992,Z4271⟩,⟨⟨Z997,(R (R Z5659 u56 56) u120 120),Z997,Z997⟩,(R u99 Z2235 99),(R Z3235 u64 64),Z4663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4775,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5714,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,(R u45 Z2337 45),(R Z3314 u120 120)⟩,⟨⟨(R u14 Z255 14),Z5230,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1383,Z6019,Z1383,Z1383⟩,(R u113 Z2553 113),Z3589⟩,⟨⟨(R u65 Z447 65),Z5371,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u103 (R u99 Z1809 99) 103),(R (R Z7088 u44 44) u108 108),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,Z2787,Z3875⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5541,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2048,(R Z7631 u64 64),Z2048,Z2048⟩,Z3031,Z4422⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4826,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1144 u85 85) u88 88),(R (R Z5748 u56 56) u120 120),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,(R u109 (R u103 Z2410 103) 109),Z3352⟩,⟨⟨(R Z298 u78 78),Z5257,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1439 u12 12),(R (R Z6799 u44 44) u108 108),(R Z1439 u12 12),(R Z1439 u12 12)⟩,(R u113 Z2612 113),Z3668⟩,⟨⟨(R Z510 u78 78),(R (R Z5414 u56 56) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1863,(R Z7240 u92 92),Z1863,Z1863⟩,(R u113 Z2933 113),Z4006⟩,⟨⟨Z924,Z5598,Z924,Z924⟩,⟨(R u109 Z2122 109),(R (R Z7751 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3052,(R (R Z4497 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4858,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1203 24),Z5799,(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u80 Z2477 80),Z3454⟩,⟨⟨(R u103 Z336 103),Z5296,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1567 29),(R Z6862 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2670,Z3759⟩,⟨⟨(R u76 Z546 76),Z5455,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1943,(R Z7394 u64 64),Z1943,Z1943⟩,Z2975,(R (R Z4237 u56 56) u120 120)⟩,⟨⟨Z979,(R (R Z5643 u56 56) u120 120),Z979,Z979⟩,⟨(R Z2186 u108 108),(R (R (R Z7829 u44 44) u64 64) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u45 (R u29 Z3115 29) 45),Z4545⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5195,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1321,(R (R Z5853 u56 56) u120 120),Z1321,Z1321⟩,(R u113 Z2514 113),Z3505⟩,⟨⟨(R u24 Z365 24),Z5341,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1750,(R (R Z6952 u44 44) u108 108),Z1750,Z1750⟩,Z2751,Z3824⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),Z5501,(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨(R u103 (R u99 Z2004 99) 103),(R (R Z7549 u44 44) u108 108),(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,Z2998,Z4306⟩,⟨⟨(R u24 Z1002 24),(R (R Z5668 u56 56) u120 120),(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R u45 Z2302 45),(R (R Z3259 u95 95) u125 125),Z4683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4782,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1065,Z5723,Z1065,Z1065⟩,(R u109 Z2357 109),Z3319⟩,⟨⟨(R u14 Z267 14),Z5236,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R (R (R Z1409 u89 89) u92 92) u95 95),(R (R Z6643 u44 44) u108 108),(R (R (R Z1409 u89 89) u92 92) u95 95),(R (R (R Z1409 u89 89) u92 92) u95 95)⟩,(R u113 Z2558 113),Z3613⟩,⟨⟨(R u14 Z466 14),Z5385,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1831,Z7129,Z1831,Z1831⟩,(R (R Z2812 u39 39) u56 56),Z3880⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5568 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z2061 103),(R (R (R Z7705 u44 44) u92 92) u108 108),(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3035,Z4435⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4835,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1152 24),(R (R Z5757 u56 56) u120 120),(R u24 Z1152 24),(R u24 Z1152 24)⟩,(R u109 Z2421 109),Z3382⟩,⟨⟨Z305,(R (R Z5264 u56 56) u120 120),Z305,Z305⟩,⟨(R u94 (R u93 Z1528 93) 94),Z6810,(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,(R u113 Z2616 113),Z3715⟩,⟨⟨Z529,Z5429,Z529,Z529⟩,⟨(R u109 Z1905 109),(R (R (R Z7277 u44 44) u64 64) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2953,Z4026⟩,⟨⟨Z933,Z5606,Z933,Z933⟩,⟨Z2156,(R Z7767 u64 64),Z2156,Z2156⟩,Z3067,Z4507⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1209 24),(R (R Z5811 u56 56) u120 120),(R u24 Z1209 24),(R u24 Z1209 24)⟩,(R u49 Z2493 49),Z3460⟩,⟨⟨Z343,Z5302,Z343,Z343⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R Z6877 u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,(R Z2677 u120 120),Z3763⟩,⟨⟨Z551,Z5461,Z551,Z551⟩,⟨Z1961,Z7496,Z1961,Z1961⟩,Z2983,Z4254⟩,⟨⟨Z988,(R (R Z5648 u56 56) u120 120),Z988,Z988⟩,⟨Z2205,(R Z7841 u64 64),Z2205,Z2205⟩,(R (R Z3182 u30 30) u64 64),(R (R Z4575 u56 56) u120 120)⟩⟩,⟨⟨⟨Z190,Z5205,Z190,Z190⟩,⟨(R Z1328 u30 30),(R (R Z5857 u56 56) u120 120),(R Z1328 u30 30),(R Z1328 u30 30)⟩,(R u113 (R Z2521 u97 97) 113),Z3545⟩,⟨⟨(R Z375 u16 16),Z5351,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1755,Z6966,Z1755,Z1755⟩,Z2768,Z3847⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5505 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u103 (R u99 Z2010 99) 103),(R Z7560 u64 64),(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,Z3009,Z4350⟩,⟨⟨(R u24 Z1007 24),(R (R Z5689 u56 56) u120 120),(R u24 Z1007 24),(R u24 Z1007 24)⟩,(R u109 Z2315 109),Z3291,(R (R Z4694 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4714 u56 56) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1025,(R (R Z5702 u56 56) u120 120),Z1025,Z1025⟩,Z2329,Z3300⟩,⟨⟨(R u1 Z207 1),Z5213,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1363,(R (R Z5865 u56 56) u120 120),Z1363,Z1363⟩,(R u49 Z2530 49),Z3566⟩,⟨⟨(R u80 Z394 80),Z5361,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R Z1761 u97 97),(R (R Z6994 u44 44) u108 108),(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2779,Z3857⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5528 u56 56) u120 120),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u103 (R u99 Z2021 99) 103),(R Z7596 u64 64),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,Z3018,Z4362⟩⟩,⟨⟨⟨Z35,Z4810,Z35,Z35⟩,⟨Z1105,Z5737,Z1105,Z1105⟩,(R u45 Z2383 45),Z3326⟩,⟨⟨Z285,Z5244,Z285,Z285⟩,⟨Z1418,(R Z6720 u92 92),Z1418,Z1418⟩,(R u49 Z2586 49),Z3619⟩,⟨⟨(R u76 Z488 76),Z5402,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R Z1843 u35 35) u44 44),(R (R (R Z7157 u44 44) u64 64) u108 108),(R (R Z1843 u35 35) u44 44),(R (R Z1843 u35 35) u44 44)⟩,Z2831,Z3886⟩,⟨⟨Z904,(R (R Z5581 u56 56) u120 120),Z904,Z904⟩,⟨(R Z2082 u120 120),(R (R Z7722 u64 64) u92 92),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3043,Z4467⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4845 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1167,(R (R Z5775 u56 56) u120 120),Z1167,Z1167⟩,(R (R Z2456 u44 44) u64 64),Z3418⟩,⟨⟨(R Z324 u39 39),(R (R Z5273 u56 56) u120 120),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u94 (R Z1552 u78 78) 94),(R Z6833 u92 92),(R u94 (R Z1552 u78 78) 94),(R u94 (R Z1552 u78 78) 94)⟩,(R Z2653 u56 56),Z3724⟩,⟨⟨(R Z537 u12 12),Z5437,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1924,Z7314,Z1924,Z1924⟩,Z2964,Z4039⟩,⟨⟨Z959,Z5615,Z959,Z959⟩,⟨Z2170,(R (R Z7801 u44 44) u108 108),Z2170,Z2170⟩,Z3089,Z4527⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z4890 u56 56) u120 120),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R (R u24 Z1224 24) u56 56),Z5844,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,(R u49 Z2505 49),Z3467⟩,⟨⟨Z353,(R (R Z5309 u56 56) u120 120),Z353,Z353⟩,⟨Z1712,(R Z6906 u92 92),Z1712,Z1712⟩,(R u49 Z2693 49),Z3774⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5490 u56 56) u120 120),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1969,(R (R Z7521 u64 64) u92 92),Z1969,Z1969⟩,Z2988,Z4267⟩,⟨⟨(R u24 Z994 24),Z5654,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u99 Z2229 99),(R Z7851 u64 64),(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3211,(R (R Z4657 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4727,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1038 u88 88),Z5708,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u45 (R u14 Z2333 14) 45),Z3309⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z5219,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1376,(R (R Z5871 u56 56) u120 120),Z1376,Z1376⟩,(R u113 Z2550 113),Z3581⟩,⟨⟨(R u1 Z414 1),Z5368,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u103 (R u99 Z1797 99) 103),(R (R Z7017 u44 44) u108 108),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,(R Z2783 u120 120),Z3868⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5538 u56 56) u120 120),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z2041,(R (R (R Z7617 u44 44) u64 64) u108 108),Z2041,Z2041⟩,Z3028,(R (R Z4405 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4822 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 Z1138 94),(R (R Z5743 u56 56) u120 120),(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R u45 Z2395 45),Z3339⟩,⟨⟨(R Z294 u78 78),Z5253,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1426,(R (R Z6741 u44 44) u108 108),Z1426,Z1426⟩,(R u113 Z2603 113),Z3639⟩,⟨⟨(R u76 Z500 76),Z5410,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u99 Z1850 99),(R Z7204 u92 92),(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u49 Z2895 49),Z3999⟩,⟨⟨Z921,Z5588,Z921,Z921⟩,⟨(R u109 Z2115 109),Z7743,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3048,Z4486⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4855 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R Z5785 u56 56) u120 120),(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R (R Z1198 u85 85) u88 88) u95 95)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3428⟩,⟨⟨Z332,Z5282,Z332,Z332⟩,⟨(R u29 Z1557 29),(R (R Z6856 u44 44) u108 108),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2664,Z3741⟩,⟨⟨(R u76 Z543 76),Z5449,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1936,(R (R Z7370 u44 44) u108 108),Z1936,Z1936⟩,Z2970,Z4194⟩,⟨⟨Z969,(R (R Z5634 u56 56) u120 120),Z969,Z969⟩,⟨(R Z2183 u108 108),(R (R Z7821 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R Z3102 u92 92) u108 108),(R (R Z4538 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4900 u56 56) u120 120),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1310,(R (R Z5849 u56 56) u120 120),Z1310,Z1310⟩,(R u113 Z2510 113),Z3498⟩,⟨⟨(R u24 Z359 24),(R (R Z5323 u56 56) u120 120),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1735,Z6927,Z1735,Z1735⟩,(R (R Z2731 u85 85) u125 125),Z3818⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z5497,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨Z1974,(R (R Z7539 u44 44) u108 108),Z1974,Z1974⟩,Z2993,Z4294⟩,⟨⟨Z998,Z5660,Z998,Z998⟩,(R Z2238 u108 108),Z3237,Z4671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4777,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),Z5718,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u45 (R u14 Z2338 14) 45),(R Z3315 u120 120)⟩,⟨⟨(R u14 Z261 14),(R (R Z5231 u56 56) u120 120),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1406,(R (R Z6375 u44 44) u108 108),Z1406,Z1406⟩,(R u113 Z2554 113),Z3591⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z5372,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z7106 u64 64),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,Z2802,Z3876⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5547 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z2057 103),(R Z7689 u92 92),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3032,Z4423⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4827,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1148,(R (R Z5749 u56 56) u120 120),Z1148,Z1148⟩,(R u109 Z2411 109),Z3355⟩,⟨⟨(R Z299 u78 78),Z5259,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u29 Z1476 29),Z6800,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 (R u99 Z2613 99) 113),Z3675⟩,⟨⟨Z512,Z5417,Z512,Z512⟩,⟨(R Z1870 u108 108),Z7249,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R (R Z2942 u89 89) u125 125),Z4010⟩,⟨⟨Z926,Z5599,Z926,Z926⟩,⟨(R u109 Z2128 109),(R (R (R Z7753 u44 44) u64 64) u108 108),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3054,(R (R Z4498 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4864 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1204 24),Z5801,(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R u80 Z2481 80),Z3455⟩,⟨⟨Z340,Z5297,Z340,Z340⟩,⟨(R u29 Z1568 29),(R (R Z6863 u44 44) u108 108),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2674,Z3760⟩,⟨⟨(R u76 Z547 76),Z5457,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1946,(R Z7490 u92 92),Z1946,Z1946⟩,Z2976,(R (R Z4238 u56 56) u120 120)⟩,⟨⟨Z980,Z5644,Z980,Z980⟩,⟨Z2187,(R (R Z7830 u44 44) u108 108),Z2187,Z2187⟩,(R u45 (R u29 Z3121 29) 45),Z4547⟩⟩,⟨⟨⟨(R u76 Z184 76),Z5197,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1322,Z5854,Z1322,Z1322⟩,(R u113 Z2515 113),Z3506⟩,⟨⟨Z366,Z5347,Z366,Z366⟩,⟨Z1751,Z6954,Z1751,Z1751⟩,Z2752,Z3825⟩,⟨⟨Z724,Z5502,Z724,Z724⟩,⟨(R u103 Z2007 103),(R (R Z7550 u44 44) u108 108),(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2999,Z4310⟩,⟨⟨Z1003,Z5669,Z1003,Z1003⟩,(R u45 (R Z2312 u13 13) 45),(R (R Z3260 u95 95) u125 125),Z4687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4795 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,Z5724,Z1095,Z1095⟩,(R u109 Z2358 109),Z3320⟩,⟨⟨Z270,Z5237,Z270,Z270⟩,⟨(R (R Z1410 u89 89) u92 92),(R (R (R Z6651 u44 44) u64 64) u108 108),(R (R Z1410 u89 89) u92 92),(R (R Z1410 u89 89) u92 92)⟩,Z2574,Z3614⟩,⟨⟨(R u14 Z476 14),(R (R Z5386 u56 56) u120 120),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1834,(R Z7136 u64 64),Z1834,Z1834⟩,(R u103 Z2827 103),Z3881⟩,⟨⟨Z883,Z5570,Z883,Z883⟩,⟨(R u103 Z2063 103),(R (R (R Z7712 u44 44) u92 92) u108 108),(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z3037,Z4447⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4836,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1154 24),Z5759,(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u109 (R u103 Z2422 103) 109),Z3385⟩,⟨⟨Z308,Z5265,Z308,Z308⟩,⟨(R u94 (R u93 Z1530 93) 94),(R (R Z6811 u44 44) u108 108),(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,(R u113 (R u99 Z2617 99) 113),Z3716⟩,⟨⟨Z530,Z5430,Z530,Z530⟩,⟨(R u109 Z1906 109),Z7307,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2958,Z4027⟩,⟨⟨Z934,Z5607,Z934,Z934⟩,⟨(R Z2157 u44 44),(R (R Z7797 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R (R Z3078 u44 44) u64 64),Z4510⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z4885 u56 56) u120 120),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u24 Z1212 24),(R (R Z5812 u56 56) u120 120),(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R u49 Z2494 49),Z3462⟩,⟨⟨(R u103 Z344 103),(R (R Z5303 u56 56) u120 120),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u94 (R u80 Z1648 80) 94),(R Z6882 u64 64),(R u94 (R u80 Z1648 80) 94),(R u94 (R u80 Z1648 80) 94)⟩,(R Z2679 u120 120),Z3764⟩,⟨⟨Z554,Z5463,Z554,Z554⟩,⟨Z1962,(R Z7500 u64 64),Z1962,Z1962⟩,Z2984,Z4261⟩,⟨⟨Z989,(R (R Z5649 u56 56) u120 120),Z989,Z989⟩,⟨(R (R Z2210 u35 35) u44 44),(R Z7842 u64 64),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,(R Z3183 u30 30),(R (R Z4605 u56 56) u120 120)⟩⟩,⟨⟨⟨Z194,Z5206,Z194,Z194⟩,⟨(R Z1330 u30 30),(R (R Z5858 u56 56) u120 120),(R Z1330 u30 30),(R Z1330 u30 30)⟩,Z2522,Z3555⟩,⟨⟨Z380,Z5352,Z380,Z380⟩,⟨Z1756,(R Z6984 u92 92),Z1756,Z1756⟩,Z2769,Z3848⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5506,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u103 Z2013 103),(R Z7563 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z3011,(R (R Z4353 u56 56) u120 120)⟩,⟨⟨(R u24 Z1008 24),Z5691,(R u24 Z1008 24),(R u24 Z1008 24)⟩,(R u109 Z2318 109),Z3293,(R (R Z4695 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22281 ok22281)
