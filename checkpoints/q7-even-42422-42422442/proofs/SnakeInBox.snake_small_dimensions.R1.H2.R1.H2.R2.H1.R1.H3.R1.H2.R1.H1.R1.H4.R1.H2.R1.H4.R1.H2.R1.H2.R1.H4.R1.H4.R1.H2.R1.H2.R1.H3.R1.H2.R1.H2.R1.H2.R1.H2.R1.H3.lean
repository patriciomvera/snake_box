import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s36717 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 57349) (lf 57349)) (node (lf 57728185999369) (lf 112155286831139) (lf 57728185999369) (lf 57728185999369)) (node (lf 6912811079) (lf 7822338317239982850094) (lf 6912811079) (lf 6912811079)) (node (lf 15503777959) (lf 8781397854696597929998) (lf 15503777959) (lf 15503777959))) (node (node (lf 1122439) (lf 3293511) (lf 1122439) (lf 1122439)) (node (lf 11142112669538808283150) (lf 1144031966183538774) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130306960629957) (lf 9298276005921082507318) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735087) (lf 1153052357497307172) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161207443) (lf 3539325) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 100062001020958) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653250196) (lf 96766151057416) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2023543) (lf 8707800052675719594040) (lf 2023543) (lf 2023543))) (node (node (lf 352291) (lf 810742494416699427) (lf 352291) (lf 352291)) (node (lf 2056347) (lf 1116985074618204200) (lf 2056347) (lf 2056347)) (node (lf 778271) (lf 8781289765007005958152) (lf 778271) (lf 778271)) (lf 2056435))) (node (node (node (lf 1335443) (lf 3490079) (lf 1335443) (lf 1335443)) (node (lf 128104984289445) (lf 136347495456832) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874311) (lf 9297978767246163886132) (lf 57729796874311) (lf 57729796874311)) (node (lf 1117020816129425608) (lf 1153011674492731412) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7453250302387237781643) (lf 3490135) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715618958) (lf 810740295393411102) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920488879407054918) (lf 116554675683392) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 202317388120144) (lf 8707800042780114944038) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 117110136283269) (lf 95668450738206) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 1135017065582231582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553853078) (lf 96768030367780) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775538391) (lf 8707800059272789360708) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 99517413531813) (lf 95668450885678) (lf 99517413531813) (lf 99517413531813)) (node (lf 138551150149804) (lf 6715398563727063498796) (lf 138551150149804) (lf 138551150149804)) (node (lf 1892581) (lf 882802293115224072) (lf 1892581) (lf 1892581)) (lf 9445872513899808129212))) (node (node (node (lf 13221601413) (lf 3359023) (lf 13221601413) (lf 13221601413)) (node (lf 7181033515) (lf 1135017070347386952) (lf 7181033515) (lf 7181033515)) (node (lf 128107132035269) (lf 918833286473154612) (lf 128107132035269) (lf 128107132035269)) (node (lf 8389501035) (lf 11812388886) (lf 8389501035) (lf 8389501035))) (node (node (lf 1171471) (lf 3309923) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 954857684640038942) (lf 16308953267) (lf 16308953267)) (node (lf 14027423944) (lf 9371864833728054919240) (lf 14027423944) (lf 14027423944)) (node (lf 68727329415221) (lf 13154779204) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14429642887) (lf 116553870237726) (lf 14429642887) (lf 14429642887)) (node (lf 11511308765289750364200) (lf 136347495694366) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1827019) (lf 101166882185272) (lf 1827019) (lf 1827019)) (node (lf 9372063017957968363702) (lf 1153049061244076102) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 30239321546759) (lf 954862087988478004) (lf 30239321546759) (lf 30239321546759)) (node (lf 1441187619047702584) (lf 954857684640202796) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 1153029265873731592) (lf 7047258181) (lf 7047258181)) (lf 9445881521099733975230))) (node (node (node (lf 11208302727) (lf 3391803) (lf 11208302727) (lf 11208302727)) (node (lf 11068532865973856010252) (lf 116554675683395) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1053954476615417994) (lf 1116992771199598646) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127393965) (lf 1098975077108449316) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1712271) (lf 3277175) (lf 1712271) (lf 1712271)) (node (lf 99517816152213) (lf 1144009971319816222) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327672045637) (lf 1135019264605683788) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028069) (lf 1071984266475061352) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269899) (lf 139646432993310) (lf 1269899) (lf 1269899)) (node (lf 516147) (lf 7896017203845363302440) (lf 516147) (lf 516147)) (node (lf 8389369933) (lf 15570526312) (lf 8389369933) (lf 8389369933)) (node (lf 141303956283625) (lf 1153052362060709992) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 127005875298439) (lf 107214598045750) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681079912863791333380) (lf 810743596881182766) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 9076897037348888281096) (lf 15369543845) (lf 15369543845)) (lf 3326211)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277079) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920940896786378424328) (lf 116553870237760) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 98531217821732469624815622) (lf 9371864819434403758126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121032805) (lf 8560117990604973473806) (lf 8121032805) (lf 8121032805))) (node (node (lf 11342520453) (lf 3457357) (lf 11342520453) (lf 11342520453)) (node (lf 11142328850567594819598) (lf 136352529055840) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707800064226900869260) (lf 963880277192015936) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144045712696983726) (lf 1044931881714122790) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3556941843) (lf 3441023) (lf 3556941843) (lf 3556941843)) (node (lf 93696104730989123407855654) (lf 109955995140126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426781003799) (lf 936833943771676680) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511223) (lf 17181376568) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1400995) (lf 94568939257900) (lf 1400995) (lf 1400995)) (node (lf 4362575917) (lf 900812290893873192) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348688) (lf 6125057697579801018376) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14020088513050675216444))) (node (node (node (lf 872488965) (lf 3309861) (lf 872488965) (lf 872488965)) (node (lf 128104984289417) (lf 138546787147840) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535120437257) (lf 954862082686713908) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129196200) (lf 828759098391986196) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3020005381) (lf 3490139) (lf 3020005381) (lf 3020005381)) (node (lf 11879702697) (lf 954855485616750622) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 117654187327552) (lf 1712209) (lf 1712209)) (node (lf 111830139851395719213236274) (lf 8707908129171172032550) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 47830836371475) (lf 98960543219742) (lf 47830836371475) (lf 47830836371475)) (node (lf 1515577) (lf 112156629106718) (lf 1515577) (lf 1515577)) (node (lf 1007709) (lf 11007123492) (lf 1007709) (lf 1007709)) (node (lf 140204444672183) (lf 130855037943876) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 125906229469349) (lf 95663954616366) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592287) (lf 783720899605282860) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 1044931879700856840) (lf 1876131) (lf 1876131)) (lf 14093884496544902529086))) (node (node (node (lf 7231862348606289805445) (lf 3309875) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772000427) (lf 954875284275494988) (lf 15772000427) (lf 15772000427)) (node (lf 1044945627757707400) (lf 954862083492184116) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315693645) (lf 108861718052886) (lf 7315693645) (lf 7315693645))) (node (node (lf 25840603750407) (lf 3285391) (lf 25840603750407) (lf 25840603750407)) (node (lf 29140480991253) (lf 1135001672419213342) (lf 29140480991253) (lf 29140480991253)) (node (lf 102158438002440724053245970) (lf 9150548940839411433544) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528305913909) (lf 13288996934) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 963870385950048390) (lf 117660831105054) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416639145) (lf 1144050653250650142) (lf 12416639145) (lf 12416639145)) (node (lf 1728667) (lf 135251742384246) (lf 1728667) (lf 1728667)) (node (lf 66528440393785) (lf 135253889826896) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 56628003266567) (lf 98962489376803) (lf 56628003266567) (lf 56628003266567)) (node (lf 175926223011896) (lf 1135001672419377196) (lf 175926223011896) (lf 175926223011896)) (node (lf 7852564549) (lf 8707800026287440527368) (lf 7852564549) (lf 7852564549)) (lf 141304291885304))) (node (node (node (lf 11208417415) (lf 3408193) (lf 11208417415) (lf 11208417415)) (node (lf 130304007577765) (lf 1135023665269669972) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 900819987475267638) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930401964) (lf 8560118002699601379364) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1450125) (lf 3424633) (lf 1450125) (lf 1450125)) (node (lf 134702859460757) (lf 918833285130780702) (lf 134702859460757) (lf 134702859460757)) (node (lf 12544308438262509879316) (lf 1135023662652194900) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 136905641205941) (lf 1108016362028974190) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 156136825651212) (lf 92363272028195) (lf 156136825651212) (lf 156136825651212)) (node (lf 11585104751533025017898) (lf 9371756729744811786280) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 16980353237) (lf 15973179502) (lf 16980353237) (lf 16980353237)) (lf 1153058410315284712)) (node (node (lf 8486322021408760414342) (lf 954863182198366262) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 112713432342661) (lf 900815587818078254) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798663) (lf 107761535320076) (lf 7986798663) (lf 7986798663)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 1335429) (lf 1335429)) (node (lf 128104447402149) (lf 117653516083264) (lf 128104447402149) (lf 128104447402149)) (node (lf 963880284776317062) (lf 1116988373153349678) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66527500509225) (lf 108861181181966) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13490266249) (lf 3457359) (lf 13490266249) (lf 13490266249)) (node (lf 131403519221927) (lf 139646433230883) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436432399) (lf 1144024264971190336) (lf 5436432399) (lf 5436432399)) (node (lf 7449976937) (lf 7674674288259443916838) (lf 7449976937) (lf 7449976937))) (node (node (lf 5704687637) (lf 107213926793251) (lf 5704687637) (lf 5704687637)) (node (lf 93696104730988573316399126) (lf 6442975262) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12618104422856248672278) (lf 1044920334828765192) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 69826975031351) (lf 1153051259327840312) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 24741763391493) (lf 94568939520044) (lf 24741763391493) (lf 24741763391493)) (node (lf 499765) (lf 9298077839840896450600) (lf 499765) (lf 499765)) (node (lf 193520556802128) (lf 8707601867903835865096) (lf 193520556802128) (lf 193520556802128)) (lf 141304224719069))) (node (node (node (lf 1409392645) (lf 3408169) (lf 1409392645) (lf 1409392645)) (node (lf 8560118005452542083208) (lf 139646432993344) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12101532526851584983048) (lf 1135006070465888308) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 109412288176133265261412394) (lf 108861583835156) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 11610988683) (lf 3408225) (lf 11610988683) (lf 11610988683)) (node (lf 3691421747) (lf 1134999473395925022) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 136347495694400) (lf 6510223433) (lf 6510223433)) (node (lf 16577880243) (lf 12349472824) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832447049751) (lf 107214597963806) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558569) (lf 116554675683358) (lf 35737953558569) (lf 35737953558569)) (node (lf 680011) (lf 96768164585510) (lf 680011) (lf 680011)) (node (lf 140204310421719) (lf 114362497499206) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 125905692565637) (lf 819754099167117364) (lf 125905692565637) (lf 125905692565637)) (node (lf 8523341879) (lf 7379508371979579588652) (lf 8523341879) (lf 8523341879)) (node (lf 1892515) (lf 7674674271766769500168) (lf 1892515) (lf 1892515)) (lf 141304358953199))) (node (node (node (lf 2617319431) (lf 3522869) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 112156629106755) (lf 1417261) (lf 1417261)) (node (lf 630859) (lf 1144013269855109172) (lf 630859) (lf 630859)) (node (lf 7315497005) (lf 6789149506826970382372) (lf 7315497005) (lf 7315497005))) (node (node (lf 9961448981879698046982) (lf 3482023) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 64325255864357) (lf 95661806960670) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 1135017065582428232) (lf 16309215443) (lf 16309215443)) (node (lf 112434676557187077582389300) (lf 1044949474571255888) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1237129) (lf 13087014942) (lf 1237129) (lf 1237129)) (node (lf 136901614280873) (lf 774711501327269928) (lf 136901614280873) (lf 136901614280873)) (node (lf 1810525) (lf 12349300792) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466164280) (lf 1153051260938453072) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 100617059377319) (lf 1116991674574110772) (lf 100617059377319) (lf 100617059377319)) (node (lf 614467) (lf 954857685445673004) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 127552476479496) (lf 16443580645) (lf 16443580645)) (lf 3162371))) (node (node (node (lf 1122313) (lf 3522881) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486564) (lf 117658683703382) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344237589254090412032012) (lf 918834385984782390) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960495) (lf 1153029267752779812) (lf 7449960495) (lf 7449960495))) (node (node (lf 1712265) (lf 3187075) (lf 1712265) (lf 1712265)) (node (lf 9002857885867424759956) (lf 1116991671687872542) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206597) (lf 1144031961552781398) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664330421) (lf 107764488110136) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1288063580368977934) (lf 954855490918711336) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1548443) (lf 819747497601056808) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 2097307) (lf 6510338135) (lf 6510338135)) (lf 1153058410315186360)) (node (node (lf 22542605918217) (lf 100062001127478) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747289221) (lf 95663954591790) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 17181016076) (lf 16577798375) (lf 16577798375)) (lf 3211529)))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 1597575) (lf 1597575)) (node (lf 128105521160359) (lf 6442999872) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 7379517383576880857140) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 17181032462) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5033271307) (lf 3424597) (lf 5033271307) (lf 5033271307)) (node (lf 7010555477762724118670) (lf 1135043456478969976) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7449698375) (lf 1117004865827602496) (lf 7449698375) (lf 7449698375)) (node (lf 1657385143260479568) (lf 8781478932684030279718) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 117110136283283) (lf 117660831105059) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322663) (lf 918844280247222302) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951430) (lf 10403037198) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113038991888536552793096246) (lf 8707755023276515573828) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 88253503491431971867082756) (lf 1135001675037114412) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1024061) (lf 1134999473396383784) (lf 1024061) (lf 1024061)) (node (lf 942183) (lf 8560036922513145774088) (lf 942183) (lf 942183)) (lf 139104664527069))) (node (node (node (lf 4630814725) (lf 3375405) (lf 4630814725) (lf 4630814725)) (node (lf 3154485291) (lf 963880284506996808) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 900818887963639860) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 1153055654958497812) (lf 16040943819) (lf 16040943819))) (node (node (lf 13758472325) (lf 3514795) (lf 13758472325) (lf 13758472325)) (node (lf 12282405043) (lf 819749693805658142) (lf 12282405043) (lf 12282405043)) (node (lf 5436448841) (lf 1144050653250650176) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867123) (lf 1107986675215024184) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10256777044239291965446) (lf 13086752798) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 66524816023605) (lf 117654187327518) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810635) (lf 11141341222) (lf 1810635) (lf 1810635)) (node (lf 140204310323383) (lf 130855172161606) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8412526037914533249156) (lf 107214463828020) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292335) (lf 819749696624312364) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 1153022668803866632) (lf 1990851) (lf 1990851)) (lf 141304358887615))) (node (node (node (lf 4764852231) (lf 3178809) (lf 4764852231) (lf 4764852231)) (node (lf 11068316684945203691532) (lf 963886874261880899) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 614411) (lf 918834384642506806) (lf 614411) (lf 614411)) (node (lf 139104127639725) (lf 828759099465728036) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1171597) (lf 3195253) (lf 1171597) (lf 1171597)) (node (lf 93091568025198314593337380) (lf 963865983540641822) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 9372081006510169096264) (lf 1744981) (lf 1744981)) (node (lf 136905641320629) (lf 15570698344) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1515669) (lf 138549404860446) (lf 1515669) (lf 1515669)) (node (lf 516157) (lf 9150368779262130241576) (lf 516157) (lf 516157)) (node (lf 794717) (lf 16845930564) (lf 794717) (lf 794717)) (node (lf 136905775554793) (lf 17181802604) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 127005875314855) (lf 1144013269854871604) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663171) (lf 1135001672419639340) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 135249057988616) (lf 15906676933) (lf 15906676933)) (lf 3227907))) (node (node (node (lf 9740205152082650513412) (lf 3293509) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8707709976289488437388) (lf 1117010368419266646) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871749) (lf 963870382258569270) (lf 130305886871749) (lf 130305886871749)) (node (lf 1040495) (lf 17181212708) (lf 1040495) (lf 1040495))) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 900819985864507422) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 698136016694919176) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298276040563618382004) (lf 108863999754296) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10551960982613777367054) (lf 107213658783784) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1466539) (lf 918826688061112360) (lf 1466539) (lf 1466539)) (node (lf 778327) (lf 140753058881640) (lf 778327) (lf 778327)) (lf 1007731)) (node (node (lf 57727112241161) (lf 1144014369366499382) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670170696942895236) (lf 900815589428756526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 8560027918612425900046) (lf 16040911047) (lf 16040911047)) (lf 3195149))))) (node (node (node (node (node (lf 548869) (lf 3277077) (lf 548869) (lf 548869)) (node (lf 10920724715757726105608) (lf 112163272884288) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 6912925767) (lf 7896125293534955274286) (lf 6912925767) (lf 6912925767)) (node (lf 1908841) (lf 1044931880103510030) (lf 1908841) (lf 1908841))) (node (node (lf 11342520455) (lf 3375433) (lf 11342520455) (lf 11342520455)) (node (lf 11142328850567594852390) (lf 136347495694371) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130305886822541) (lf 9372080996614564446262) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773485231) (lf 1153055656032239652) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161436819) (lf 3359103) (lf 14161436819) (lf 14161436819)) (node (lf 65424633258007) (lf 1116992771199516702) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 138000521560072) (lf 1761367) (lf 1761367)) (node (lf 66528440377431) (lf 129754720993336) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 417827) (lf 810742501865848876) (lf 417827) (lf 417827)) (node (lf 9224227824150015983770) (lf 1134999473396121640) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523603999) (lf 6789068426640514777096) (lf 8523603999) (lf 8523603999)) (lf 2056427))) (node (node (node (lf 1597587) (lf 3522847) (lf 1597587) (lf 1597587)) (node (lf 128104447385737) (lf 136352529055808) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120453641) (lf 9371765743541136310324) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117020816129425576) (lf 792724803814735892) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1155085) (lf 3539287) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 819747494782369822) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322848423588385046542) (lf 1117009263874179136) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1990771) (lf 8781587019075087368230) (lf 1990771) (lf 1990771))) (node (node (lf 954862087049461892) (lf 107214061027358) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076626847213796245654) (lf 1144024264971190302) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 828752501791981604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775538359) (lf 1153035866970128452) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 95119098552453) (lf 107214061174830) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564735) (lf 783720897457799212) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 891809492369981448) (lf 1925349) (lf 1925349)) (lf 9335178535360133824700))) (node (node (node (lf 11074183301) (lf 3408175) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 1144024264971190307) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476249747652) (lf 9150503893848021368884) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315742797) (lf 1071953478404653078) (lf 7315742797) (lf 7315742797))) (node (node (lf 25840603750411) (lf 3342691) (lf 25840603750411) (lf 25840603750411)) (node (lf 16308920467) (lf 963864884028997662) (lf 16308920467) (lf 16308920467)) (node (lf 1728595) (lf 7896161336625625464904) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 1044942877501489220) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429905047) (lf 116561319460894) (lf 14429905047) (lf 14429905047)) (node (lf 101717107974313) (lf 138546787385374) (lf 101717107974313) (lf 101717107974313)) (node (lf 1826971) (lf 101166881923128) (lf 1826971) (lf 1826971)) (node (lf 9150697582724241866934) (lf 127557308317776) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 56628540153895) (lf 954862082686738484) (lf 56628540153895) (lf 56628540153895)) (node (lf 1441187619047702584) (lf 963864884029161516) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 108860778528776) (lf 7047258149) (lf 7047258149)) (lf 9445881521099197104318))) (node (node (node (lf 13355786375) (lf 3522875) (lf 13355786375) (lf 13355786375)) (node (lf 97318390292645) (lf 116561319559252) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 1135007169977516086) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598604) (lf 1107982276363206692) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14027202703) (lf 3309943) (lf 14027202703) (lf 14027202703)) (node (lf 134702322573477) (lf 819754091852234782) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 1144026463994642508) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028053) (lf 140753059053672) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 156134677839884) (lf 139651063988254) (lf 156134677839884) (lf 156134677839884)) (node (lf 516139) (lf 810740298346299432) (lf 516139) (lf 516139)) (node (lf 761933) (lf 15570264168) (lf 761933) (lf 761933)) (node (lf 141303956283577) (lf 1153055660864077932) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6715398561535624495238) (lf 900819985864613942) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115941660810297348) (lf 819750793988456494) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 8707601870102859120652) (lf 7986815079) (lf 7986815079)) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 3293463) (lf 1106053) (lf 1106053)) (node (lf 97318121824421) (lf 116561319460928) (lf 97318121824421) (lf 97318121824421)) (node (lf 127008023060679) (lf 954858784957300782) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121032777) (lf 1153022669206519822) (lf 8121032777) (lf 8121032777))) (node (node (lf 11342520453) (lf 3490125) (lf 11342520453) (lf 11342520453)) (node (lf 97318524510375) (lf 138549404860512) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132620) (lf 109957605818432) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407344877742) (lf 1098975077242667046) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5704425491) (lf 3473791) (lf 5704425491) (lf 5704425491)) (node (lf 93696104730989123407855638) (lf 112155286831134) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 936823497538797576) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440279127) (lf 8707908139066776682552) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 1466531) (lf 107213926957100) (lf 1466531) (lf 1466531)) (node (lf 532541) (lf 9298059825442386935848) (lf 532541) (lf 532541)) (node (lf 193520556818524) (lf 792723703497785352) (lf 193520556818524) (lf 193520556818524)) (lf 14020088513050138345532))) (node (node (node (lf 1409359877) (lf 3162407) (lf 1409359877) (lf 1409359877)) (node (lf 6789194545579406164104) (lf 138551552344128) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729259970569) (lf 963869282075672628) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020815994978472) (lf 1044931880506163220) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 5167489029) (lf 3539291) (lf 5167489029) (lf 5167489029)) (node (lf 11879686313) (lf 963862685005709342) (lf 11879686313) (lf 11879686313)) (node (lf 5436448841) (lf 1117010363385823296) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 1153049059096592422) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832446984211) (lf 107214463729694) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737953558581) (lf 1117004865827602462) (lf 35737953558581) (lf 35737953558581)) (node (lf 778323) (lf 1044925283906158628) (lf 778323) (lf 778323)) (node (lf 136905775440087) (lf 134153572876356) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 125905424130181) (lf 107214061436974) (lf 125905424130181) (lf 125905424130181)) (node (lf 8523358271) (lf 9150368781461153497132) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 1098975075229401096) (lf 1925351) (lf 1925351)) (lf 14093884496544902398014))) (node (node (node (lf 1105927) (lf 3375413) (lf 1105927) (lf 1105927)) (node (lf 11745452171) (lf 963882483530252364) (lf 11745452171) (lf 11745452171)) (node (lf 1044949476249747592) (lf 963869282746941492) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7315693613) (lf 135249997512726) (lf 7315693613) (lf 7315693613))) (node (node (lf 2080497671) (lf 3375473) (lf 2080497671) (lf 2080497671)) (node (lf 64324987412517) (lf 1144008871808172062) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430150867) (lf 9298122893429356281928) (lf 14430150867) (lf 14430150867)) (node (lf 68727329300533) (lf 1044943977013116998) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1237141) (lf 6442737694) (lf 1237141) (lf 1237141)) (node (lf 136901614297257) (lf 1144052852273938462) (lf 136901614297257) (lf 136901614297257)) (node (lf 2056395) (lf 17181925552) (lf 2056395) (lf 2056395)) (node (lf 66528440295481) (lf 17181573200) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88859811084653856798556166) (lf 98966986031156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1597507) (lf 1144008871808335916) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 8781587002582412951560) (lf 7852564517) (lf 7852564517)) (lf 17249059068))) (node (node (node (lf 13355901063) (lf 3440961) (lf 13355901063) (lf 13355901063)) (node (lf 103915460010125) (lf 1144030862041055299) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162573) (lf 9150485880549023481910) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413527748780) (lf 8707691955289546227748) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1712269) (lf 3449251) (lf 1712269) (lf 1712269)) (node (lf 134702322458773) (lf 954862082686615582) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726246480931749908) (lf 1144030862041153620) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641074869) (lf 140753461706862) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1279072875734794252) (lf 92369916002344) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1564861) (lf 819747495453573160) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 15972917358) (lf 16980353229) (lf 16980353229)) (lf 9445854497302812360888)) (node (node (lf 8486322024707295297670) (lf 963870381587324982) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377215173) (lf 918829986595995694) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986798631) (lf 8707745985290935238668) (lf 7986798631) (lf 7986798631)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3473693) (lf 1597573) (lf 1597573)) (node (lf 101716705222823) (lf 117660831105088) (lf 101716705222823) (lf 101716705222823)) (node (lf 1035937878814244998) (lf 1135002771931267118) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835915977) (lf 114358739402766) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13490266249) (lf 3342675) (lf 13490266249) (lf 13490266249)) (node (lf 131404458762415) (lf 139648916504672) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436399631) (lf 954875276826345536) (lf 5436399631) (lf 5436399631)) (node (lf 7449976913) (lf 101166210285606) (lf 7449976913) (lf 7449976913))) (node (node (lf 10182981059645083369476) (lf 107214463729699) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 100617327796375) (lf 136347495432222) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038389123694614) (lf 1071941932593037320) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 113039213253971786519593046) (lf 1153052358839484472) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 55528357437477) (lf 94564442988588) (lf 55528357437477) (lf 55528357437477)) (node (lf 8389107765) (lf 954855486422417448) (lf 8389107765) (lf 8389107765)) (node (lf 843877) (lf 1153011673687425032) (lf 843877) (lf 843877)) (lf 141304224719037))) (node (node (node (lf 2483134469) (lf 3457321) (lf 2483134469) (lf 2483134469)) (node (lf 8560118009301034123400) (lf 139651063988288) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12101532530700077023240) (lf 1144013269854847028) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040960235) (lf 8560181044298291658772) (lf 16040960235) (lf 16040960235))) (node (node (lf 13758472331) (lf 3440993) (lf 13758472331) (lf 13758472331)) (node (lf 7717953587) (lf 1144006672784883742) (lf 7717953587) (lf 7717953587)) (node (lf 663625) (lf 138546787385408) (lf 663625) (lf 663625)) (node (lf 16309182643) (lf 1044936280431722552) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832446984199) (lf 4295254046) (lf 47832446984199) (lf 47832446984199)) (node (lf 66524816023607) (lf 1117009263874179102) (lf 66524816023607) (lf 66524816023607)) (node (lf 12765696389844770111562) (lf 96768164323366) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 140204310421687) (lf 1153035867104346182) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 6641602578041397330052) (lf 98960341893155) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228243487) (lf 810742497369554988) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 8560117987306438590472) (lf 1990891) (lf 1990891)) (lf 141304358953183))) (node (node (node (lf 4764803079) (lf 3359031) (lf 4764803079) (lf 4764803079)) (node (lf 24741897609229) (lf 112163273048140) (lf 24741897609229) (lf 24741897609229)) (node (lf 7181279307) (lf 9298276004821570879540) (lf 7181279307) (lf 7181279307)) (node (lf 68726792233005) (lf 8560036937906308562980) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745222795) (lf 3506545) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864341) (lf 900815587817930782) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 1144024264971386952) (lf 14430134419) (lf 14430134419)) (node (lf 112434528969722038816768052) (lf 1062963873080770640) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1515671) (lf 136350381572126) (lf 1515671) (lf 1515671)) (node (lf 16711622837) (lf 6715398561528040243240) (lf 16711622837) (lf 16711622837)) (node (lf 6510321749) (lf 12349038648) (lf 6510321749) (lf 6510321749)) (node (lf 1693419988264583224) (lf 1153055658985029712) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 96218610196615) (lf 1135006073083625524) (lf 96218610196615) (lf 96218610196615)) (node (lf 680003) (lf 963864884700430380) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 129751499767816) (lf 15638241477) (lf 15638241477)) (lf 3187075))) (node (node (node (lf 40134925950983) (lf 3547567) (lf 40134925950983) (lf 40134925950983)) (node (lf 8707655931444491223180) (lf 117654187327555) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 9150503894947532996662) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735143) (lf 108862657576996) (lf 8523735143) (lf 8523735143))) (node (node (lf 14027202697) (lf 3219847) (lf 14027202697) (lf 14027202697)) (node (lf 9002839869819446395028) (lf 1135006070465789982) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 1135043453861691488) (lf 121510330671253) (lf 121510330671253)) (node (lf 134705544077493) (lf 8707746009480191049784) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1288081172555022350) (lf 92365419511843) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1564851) (lf 9297978760649094119464) (lf 1564851) (lf 1564851)) (node (lf 794719) (lf 2097275) (lf 794719) (lf 794719)) (lf 1153058410180968632)) (node (node (lf 57727112241189) (lf 107214598307894) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172896167502018) (lf 1116988373153087534) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 6051207674188580175886) (lf 15638257863) (lf 15638257863)) (lf 3260681)))) (node (node (node (node (lf 1204363) (lf 3408159) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 13087014976) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120453701) (lf 7527091336166825705524) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835899561) (lf 792716007721582612) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2885804043) (lf 3539285) (lf 2885804043) (lf 2885804043)) (node (lf 8781505959783715651750) (lf 1144050653250650179) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5033746447) (lf 1135019264605519936) (lf 5033746447) (lf 5033746447)) (node (lf 202317522370664) (lf 9002839861568947552294) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 12147925125) (lf 92369915805726) (lf 12147925125) (lf 12147925125)) (node (lf 135801968320663) (lf 954873077803057182) (lf 135801968320663) (lf 135801968320663)) (node (lf 999917328870719638) (lf 140747891392526) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113039213253971785714155574) (lf 8781541999571487998020) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 88255274378863047984037892) (lf 810743601377476654) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685058221) (lf 1144006672785342504) (lf 12685058221) (lf 12685058221)) (node (lf 843843) (lf 8707610875103090622472) (lf 843843) (lf 843843)) (lf 9445872513900345131228))) (node (node (node (lf 11074084997) (lf 3391789) (lf 11074084997) (lf 11074084997)) (node (lf 3020251147) (lf 109957605818435) (lf 3020251147) (lf 3020251147)) (node (lf 110514274869385) (lf 9150485879449511854132) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 792723704437309462) (lf 16040943787) (lf 16040943787))) (node (node (lf 13758734477) (lf 3539297) (lf 13758734477) (lf 13758734477)) (node (lf 12148170899) (lf 94562295316510) (lf 12148170899) (lf 12148170899)) (node (lf 6510223437) (lf 1144052852273938496) (lf 6510223437) (lf 6510223437)) (node (lf 66528306159701) (lf 140749837828152) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12282159251) (lf 109964249595934) (lf 12282159251) (lf 12282159251)) (node (lf 66524279119913) (lf 1117010363385823262) (lf 66524279119913) (lf 66524279119913)) (node (lf 2056413) (lf 11141079078) (lf 2056413) (lf 2056413)) (node (lf 140204310192311) (lf 134153707094086) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8412526040113556504708) (lf 900818886352986164) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325175) (lf 9297978762848117375020) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 107761266884616) (lf 1990819) (lf 1990819)) (lf 140204310388927))) (node (node (node (lf 2617434119) (lf 3211577) (lf 2617434119) (lf 2617434119)) (node (lf 11068532865973856059428) (lf 963886881576763476) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15772262603) (lf 954863182198341686) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 11812503588) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1171593) (lf 3162487) (lf 1171593) (lf 1171593)) (node (lf 93091568025198314593337364) (lf 95663954444318) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135158341) (lf 954875277631717452) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576213) (lf 16510222454) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1515657) (lf 138546787147806) (lf 1515657) (lf 1515657)) (node (lf 499763) (lf 6715425583125804515368) (lf 499763) (lf 499763)) (node (lf 6241820749) (lf 13288824902) (lf 6241820749) (lf 6241820749)) (node (lf 136905775554745) (lf 135256305746036) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 100617059360903) (lf 100059853537315) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 1144008871808598060) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 17180983304) (lf 15906676901) (lf 15906676901)) (lf 3260675))) (node (node (node (lf 9740205152082650513412) (lf 3342661) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1433647) (lf 1135024764781297750) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 1116992771199860790) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735087) (lf 8707908128071660404772) (lf 8523735087) (lf 8523735087))) (node (node (lf 3422724115) (lf 3441021) (lf 3422724115) (lf 3422724115)) (node (lf 31339772698647) (lf 918834384642424862) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653364884) (lf 738675560167014408) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9150688575524852891828) (lf 1153030368606601272) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1335331) (lf 1144006672785104936) (lf 1335331) (lf 1335331)) (node (lf 1466523) (lf 954855485616947240) (lf 1466523) (lf 1466523)) (node (lf 8523604055) (lf 6051171642093026263048) (lf 8523604055) (lf 8523604055)) (lf 1007723)) (node (node (lf 31338833158153) (lf 109955995140131) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172895966150788) (lf 9150485876150976970798) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 8781388847497343172622) (lf 16040911015) (lf 16040911015)) (lf 3244303))))) (node (node (node (node (node (lf 548871) (lf 3293461) (lf 548871) (lf 548871)) (node (lf 10920940896786378440740) (lf 116553870213155) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 5839052807) (lf 918829987938271278) (lf 5839052807) (lf 5839052807)) (node (lf 8121032807) (lf 1107982274886811662) (lf 8121032807) (lf 8121032807))) (node (node (lf 11342520455) (lf 3457353) (lf 11342520455) (lf 11342520455)) (node (lf 11142328842320922066958) (lf 136350381572192) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707854109071898132676) (lf 918844280247222336) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773452463) (lf 828759099599945766) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 1135007169977434142) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003847) (lf 828747552714588168) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440377399) (lf 134152767569976) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1351843) (lf 819749701120606252) (lf 1351843) (lf 1351843)) (node (lf 1548349) (lf 1144006672785080360) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 792716006916276232) (lf 17114587351) (lf 17114587351)) (lf 2072701))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716705222793) (lf 138546787123235) (lf 101716705222793) (lf 101716705222793)) (node (lf 57729259986953) (lf 900818886352961588) (lf 57729259986953) (lf 57729259986953)) (node (lf 1049465172316979368) (lf 6789149498030877360148) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3020005387) (lf 3359067) (lf 3020005387) (lf 3020005387)) (node (lf 97318524526761) (lf 92363272028190) (lf 97318524526761) (lf 97318524526761)) (node (lf 12322920488879407054862) (lf 1135023662652096576) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7986913395) (lf 1153035864956862502) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 98959536447518) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 954875276826345502) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 891802896575283236) (lf 778333) (lf 778333)) (node (lf 140204444672231) (lf 127556503011396) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 125905692598437) (lf 95663954444323) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592311) (lf 7527055302971760164908) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 936845488643768328) (lf 1990885) (lf 1990885)) (lf 2089087))) (node (node (node (lf 13221666949) (lf 3457327) (lf 13221666949) (lf 13221666949)) (node (lf 11745468587) (lf 1144024264971190339) (lf 11745468587) (lf 11745468587)) (node (lf 936859236700815496) (lf 9298077846437966217268) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315742765) (lf 1107982275423682582) (lf 7315742765) (lf 7315742765))) (node (node (lf 2080497675) (lf 3359083) (lf 2080497675) (lf 2080497675)) (node (lf 8929043885775664726162) (lf 94564442800158) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 9298113886230101524552) (lf 5839167571) (lf 5839167571)) (node (lf 68727597867061) (lf 1098986073030033476) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118209782145171) (lf 117658683621406) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639157) (lf 139646433230878) (lf 12416639157) (lf 12416639157)) (node (lf 1728715) (lf 138001058758712) (lf 1728715) (lf 1728715)) (node (lf 2039929) (lf 129756331606096) (lf 2039929) (lf 2039929))) (node (node (lf 30239724199943) (lf 963869287243235380) (lf 30239724199943) (lf 30239724199943)) (node (lf 175926223028284) (lf 94564442964012) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852630117) (lf 1153030365385375752) (lf 7852630117) (lf 7852630117)) (lf 9408965512754617893054))) (node (node (node (lf 11208351879) (lf 3350935) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 1117009266760155220) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551710789) (lf 1144014369366474806) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135037413930598572) (lf 140749300858916) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1155209) (lf 3342711) (lf 1155209) (lf 1155209)) (node (lf 134702591025317) (lf 98960341893150) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509879364) (lf 963886874932985940) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104933028021) (lf 1071986465498316908) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 156136825323532) (lf 810740295393411107) (lf 156136825323532) (lf 156136825323532)) (node (lf 1007679) (lf 9150395800859894513704) (lf 1007679) (lf 1007679)) (node (lf 1024093) (lf 15838961772) (lf 1024093) (lf 1024093)) (node (lf 136905641238713) (lf 1153055660998295662) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8486322024707362447522) (lf 900827140072210486) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681115943859833552900) (lf 819750796135940142) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 828759097855115276) (lf 7047274535) (lf 7047274535)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 1138821) (lf 1138821)) (node (lf 101716168335525) (lf 117653516058659) (lf 101716168335525) (lf 101716168335525)) (node (lf 118210990497927) (lf 963865984212058158) (lf 118210990497927) (lf 118210990497927)) (node (lf 8121032745) (lf 107761669537806) (lf 8121032745) (lf 8121032745))) (node (node (lf 1384585) (lf 3539277) (lf 1384585) (lf 1384585)) (node (lf 105015240155303) (lf 138546787385411) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854107422429315212) (lf 1117002666804314176) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139654017663150) (lf 1107982276497424422) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 3556941829) (lf 3506559) (lf 3556941829) (lf 3556941829)) (node (lf 93696104703966975552176150) (lf 116553870213150) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12618104422856248672326) (lf 10402988040) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528440279095) (lf 8781695115361749106744) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 1351717) (lf 963864884028997667) (lf 1351717) (lf 1351717)) (node (lf 8389140541) (lf 9371846801737359360040) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348688) (lf 6789140484234552836104) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 114852565098911132447113276))) (node (node (node (lf 2483101701) (lf 3309863) (lf 2483101701) (lf 2483101701)) (node (lf 8560118009301034123428) (lf 139646432968739) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729796874249) (lf 98962489475124) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742795) (lf 1107982275289464852) (lf 7315742795) (lf 7315742795))) (node (node (lf 5167751181) (lf 3318163) (lf 5167751181) (lf 5167751181)) (node (lf 97318457409704) (lf 92365419511838) (lf 97318457409704) (lf 97318457409704)) (node (lf 6510223437) (lf 1135024762163740736) (lf 6510223437) (lf 6510223437)) (node (lf 16443662547) (lf 1153051258119880742) (lf 16443662547) (lf 16443662547))) (node (node (lf 30238650327047) (lf 100066497314846) (lf 30238650327047) (lf 30238650327047)) (node (lf 31339772813353) (lf 1135019264605519902) (lf 31339772813353) (lf 31339772813353)) (node (lf 778315) (lf 1044925281758674980) (lf 778315) (lf 778315)) (node (lf 136905775440055) (lf 17181474884) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 99517413499013) (lf 1116999921649516590) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309039) (lf 9371729710346070769708) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 1107982274484158472) (lf 1990887) (lf 1990887)) (lf 14093884496544365527102))) (node (node (node (lf 1006706695) (lf 3391797) (lf 1006706695) (lf 1006706695)) (node (lf 15772016811) (lf 112156629106723) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476249731208) (lf 1116991671688233012) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8389501005) (lf 17181098006) (lf 8389501005) (lf 8389501005))) (node (node (lf 3154239495) (lf 3408241) (lf 3154239495) (lf 3154239495)) (node (lf 64324987412501) (lf 810743593928343582) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309199059) (lf 9371909869724328706120) (lf 16309199059) (lf 16309199059)) (node (lf 68727329169461) (lf 140750777352262) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10134659209) (lf 10939531294) (lf 10134659209) (lf 10134659209)) (node (lf 16711622839) (lf 774711499179786280) (lf 16711622839) (lf 16711622839)) (node (lf 1663131) (lf 891813891691561016) (lf 1663131) (lf 1663131)) (node (lf 66528306077753) (lf 1153049061915164752) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88859811120682653817520134) (lf 98962489499700) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 900814489917128748) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 9076734907762302648328) (lf 6778560549) (lf 6778560549)) (lf 17249059064))) (node (node (node (lf 13356032135) (lf 3473729) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884133) (lf 1144030866671910996) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 9298059833138968330294) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 8781478931584518651940) (lf 1957999) (lf 1957999))) (node (node (lf 14027202701) (lf 3506553) (lf 14027202701) (lf 14027202701)) (node (lf 6936804533563976614036) (lf 963869282075574302) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470319301) (lf 1117010363385905238) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 140753864360052) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 34636696838159) (lf 92363473551400) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548467) (lf 7379517376979811090472) (lf 1548467) (lf 1548467)) (node (lf 138553297895628) (lf 16375832692) (lf 138553297895628) (lf 138553297895628)) (lf 1153058410315284664)) (node (node (lf 1384489) (lf 100062001020963) (lf 1384489) (lf 1384489)) (node (lf 117111478853765) (lf 954858784151830574) (lf 117111478853765) (lf 117111478853765)) (node (lf 6912794663) (lf 114358605185036) (lf 6912794663) (lf 6912794663)) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 1204359) (lf 1204359)) (node (lf 97318121824393) (lf 6442975267) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486466154191170060422) (lf 1144009971320225838) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915945) (lf 8781587005880947834894) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1006739467) (lf 3375445) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971431) (lf 139646433230915) (lf 131403384971431) (lf 131403384971431)) (node (lf 6376005647) (lf 963882476215304256) (lf 6376005647) (lf 6376005647)) (node (lf 7449944145) (lf 8560118003799113007142) (lf 7449944145) (lf 7449944145))) (node (node (lf 12147925139) (lf 98966985793588) (lf 12147925139) (lf 12147925139)) (node (lf 135801968418983) (lf 138546787123230) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804653068487) (lf 738675560569667598) (lf 135804653068487) (lf 135804653068487)) (node (lf 113039213253971786519593014) (lf 1153055657374416952) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 29139809902597) (lf 107213927219244) (lf 29139809902597) (lf 29139809902597)) (node (lf 499757) (lf 963862685677174824) (lf 499757) (lf 499757)) (node (lf 827459) (lf 792724803009429512) (lf 827459) (lf 827459)) (lf 141304224653533))) (node (node (node (lf 2483200005) (lf 3162411) (lf 2483200005) (lf 2483200005)) (node (lf 8560118009301034107016) (lf 918844288233209928) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12101532530700077006856) (lf 7527172400960118521908) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15906726091) (lf 134150351650836) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835723) (lf 3473761) (lf 112711552835723) (lf 112711552835723)) (node (lf 7717969971) (lf 783720896249823262) (lf 7717969971) (lf 7717969971)) (node (lf 794705) (lf 139646433230912) (lf 794705) (lf 794705)) (node (lf 9224480056519836713138) (lf 1062950678941237304) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10256632915856606773254) (lf 10939269150) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 66524279136297) (lf 1135023662652096542) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827037) (lf 138000521805862) (lf 1827037) (lf 1827037)) (node (lf 135805995245751) (lf 127556637229126) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8412526040113757855906) (lf 98966985769012) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341871) (lf 9297969755648862617644) (lf 8523341871) (lf 8523341871)) (node (lf 1925315) (lf 8707691939896383438856) (lf 1925315) (lf 1925315)) (lf 141304358953151))) (node (node (node (lf 1543626759) (lf 3424567) (lf 1543626759) (lf 1543626759)) (node (lf 59926403964941) (lf 1135019267223158860) (lf 59926403964941) (lf 59926403964941)) (node (lf 5167996939) (lf 9372080995515052818484) (lf 5167996939) (lf 5167996939)) (node (lf 110016824868412175078228012) (lf 8707610890496253411364) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 11745222791) (lf 3539313) (lf 11745222791) (lf 11745222791)) (node (lf 64324987297813) (lf 918829986595848222) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 9298276015816687157320) (lf 16309182611) (lf 16309182611)) (node (lf 139104933028083) (lf 1071971072335528016) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12416376969) (lf 136347495456798) (lf 12416376969) (lf 12416376969)) (node (lf 16711622825) (lf 783718698434543656) (lf 16711622825) (lf 16711622825)) (node (lf 6510321741) (lf 13154607172) (lf 6510321741) (lf 6510321741)) (node (lf 1693419988264484920) (lf 17181769832) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 127005338443943) (lf 1144013269854748707) (lf 127005338443943) (lf 127005338443943)) (node (lf 1614019) (lf 9371909854331165917228) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 130851011411976) (lf 15638241445) (lf 15638241445)) (lf 3195139))) (node (node (node (lf 1188972292462395396) (lf 3178821) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8707709976289488486540) (lf 117660831187030) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939107644646129676) (lf 954863183003811894) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909415) (lf 114360215797796) (lf 909415) (lf 909415))) (node (node (lf 1712305) (lf 3375485) (lf 1712305) (lf 1712305)) (node (lf 9002857884217955877012) (lf 1144013269854748702) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 1144050653250650208) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513108) (lf 1153029269094957112) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1288081174635470870) (lf 92369916264488) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1564843) (lf 9371765736944066543656) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 2097403) (lf 8523620447) (lf 8523620447)) (lf 1024123)) (node (node (lf 31338833174537) (lf 1116992774085738550) (lf 31338833174537) (lf 31338833174537)) (node (lf 7822338331541218279556) (lf 1135002771931004974) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 792716007318929422) (lf 15638257831) (lf 15638257831)) (lf 3293449)))) (node (node (node (node (lf 1335435) (lf 3440927) (lf 1335435) (lf 1335435)) (node (lf 101716705222821) (lf 136347495432227) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729259987013) (lf 7822239241346715402292) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108474212521) (lf 792723704303091732) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9597722763) (lf 3359063) (lf 9597722763) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 774711497837576222) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7449698319) (lf 1144026463994478656) (lf 7449698319) (lf 7449698319)) (node (lf 202317522370640) (lf 1153022670817132582) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 14295408773) (lf 94560953065502) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 109957605818398) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 10403086356) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113039213249465437307715638) (lf 1153030369411907652) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 88255274414891845003001860) (lf 878300895061114926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980091061) (lf 9298275998224501112872) (lf 16980091061) (lf 16980091061)) (node (lf 942147) (lf 1153012773199069192) (lf 942147) (lf 942147)) (lf 9445872513900345131196))) (node (node (node (lf 10000375941) (lf 3457325) (lf 10000375941) (lf 10000375941)) (node (lf 7181017131) (lf 109964249792584) (lf 7181017131) (lf 7181017131)) (node (lf 128107132035271) (lf 9298059832039456702516) (lf 128107132035271) (lf 128107132035271)) (node (lf 9224444023324234301610) (lf 792724803948953622) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835717) (lf 3162467) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308936883) (lf 900814488306286622) (lf 16308936883) (lf 16308936883)) (node (lf 6510223433) (lf 7896125307828606435400) (lf 6510223433) (lf 6510223433)) (node (lf 66528306159669) (lf 891820490170613828) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14429642899) (lf 112163272884254) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023593) (lf 1135024762163740702) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810587) (lf 1044926383417786406) (lf 1810587) (lf 1810587)) (node (lf 135805189939383) (lf 135253218738246) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1368103) (lf 900827139937992756) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 900814488306450476) (lf 17114325167) (lf 17114325167)) (node (lf 8929278100447367282850) (lf 8707745983091911983112) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 9445881521099734106334))) (node (node (node (lf 4764917767) (lf 3277113) (lf 4764917767) (lf 4764917767)) (node (lf 11068532857727317475340) (lf 116554675683363) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13758980235) (lf 963870381587300406) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590605) (lf 1044931881579905060) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14026924169) (lf 3211639) (lf 14026924169) (lf 14026924169)) (node (lf 93091568025198314593222676) (lf 1116988373152940062) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 46734814781461) (lf 963882476886474828) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576181) (lf 2097328) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 101165137297544) (lf 138551552344094) (lf 101165137297544) (lf 101165137297544)) (node (lf 499755) (lf 810740296198815784) (lf 499755) (lf 499755)) (node (lf 8389369941) (lf 13288562758) (lf 8389369941) (lf 8389369941)) (node (lf 141303956300009) (lf 17181868148) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 127005875364007) (lf 100066497396790) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 9298276000423524368428) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 8707908112678497615880) (lf 16443547845) (lf 16443547845)) (lf 3293443))) (node (node (node (lf 1188989886728839174) (lf 3211591) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 25841409253391) (lf 1135024766928781398) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724033677) (lf 1135007169977778230) (lf 114912724033677) (lf 114912724033677)) (node (lf 909359) (lf 1153049058962374692) (lf 909359) (lf 909359))) (node (node (lf 10134659219) (lf 3473789) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 954863182198259742) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098995421161226388) (lf 747682759421771784) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298262528114529304756) (lf 114361557975096) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 303139) (lf 783720896249823267) (lf 303139) (lf 303139)) (node (lf 1400987) (lf 963862685005905960) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 6789041405042750504968) (lf 6376054815) (lf 6376054815)) (lf 2072827)) (node (node (lf 57728185999397) (lf 109955995164736) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 9298059828740921819182) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 9076536752677232869390) (lf 16577781959) (lf 16577781959)) (lf 3260687))))) (node (node (node (node (node (lf 548883) (lf 3211543) (lf 548883) (lf 548883)) (node (lf 10920940896786378440712) (lf 116559171977280) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 56630687883271) (lf 9150503890549486485550) (lf 56630687883271) (lf 56630687883271)) (node (lf 7047274569) (lf 140749300678670) (lf 7047274569) (lf 7047274569))) (node (node (lf 1122437) (lf 3391821) (lf 1122437) (lf 1122437)) (node (lf 11142328850567594852366) (lf 136347495694403) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8117504253868195217548) (lf 954873077803057216) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654017663206) (lf 11812519974) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 1144014369366392862) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 47834326425623) (lf 891797947497889800) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827109511255) (lf 135252279214136) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1368227) (lf 94562295316515) (lf 1368227) (lf 1368227)) (node (lf 4362575925) (lf 7527172394363048755240) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348688) (lf 6789077433839769534472) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14020088513050675347516))) (node (node (node (lf 1089541) (lf 3195173) (lf 1089541) (lf 1089541)) (node (lf 128105521225897) (lf 138549404860480) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729796874309) (lf 918833285130879028) (lf 57729796874309) (lf 57729796874309)) (node (lf 9150634525732254580904) (lf 1153012774004375572) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5167489035) (lf 3391835) (lf 5167489035) (lf 5167489035)) (node (lf 11879702701) (lf 918826688060915742) (lf 11879702701) (lf 11879702701)) (node (lf 12322920488879407022094) (lf 1144030862041055296) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7986896979) (lf 17181229094) (lf 7986896979) (lf 7986896979))) (node (node (lf 30238650327059) (lf 98966985670686) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653868811560468630) (lf 963882476215304222) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 1130512369127571492) (lf 761939) (lf 761939)) (node (lf 140204444672215) (lf 129755526299716) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 99517145063557) (lf 95668451147822) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592303) (lf 7895990184446622285868) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 11812274184) (lf 1876163) (lf 1876163)) (lf 14093884496544902529118))) (node (node (node (lf 13221798021) (lf 3506479) (lf 13221798021) (lf 13221798021)) (node (lf 11611234443) (lf 1144024269602144328) (lf 11611234443) (lf 11611234443)) (node (lf 8560226109437932765320) (lf 9371864822732938641460) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8389501029) (lf 140749300744214) (lf 8389501029) (lf 8389501029))) (node (node (lf 3154239499) (lf 3195245) (lf 3154239499) (lf 3154239499)) (node (lf 1482805) (lf 1116987273641295902) (lf 1482805) (lf 1482805)) (node (lf 7718215763) (lf 963880277863219272) (lf 7718215763) (lf 7718215763)) (node (lf 66528306044981) (lf 936857585956028486) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 118209782145159) (lf 117653516083230) (lf 118209782145159) (lf 118209782145159)) (node (lf 136901614297269) (lf 1135043453861691422) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056403) (lf 1441947) (lf 2056403) (lf 2056403)) (node (lf 66528440393833) (lf 130855843250256) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 56628540203047) (lf 963869282075697204) (lf 56628540203047) (lf 56628540203047)) (node (lf 175926223028280) (lf 1116987273641459756) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315693637) (lf 114358336749576) (lf 7315693637) (lf 7315693637)) (lf 141304359002361))) (node (node (node (lf 13355835527) (lf 3375425) (lf 13355835527) (lf 13355835527)) (node (lf 97318390243469) (lf 1117009263874179139) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162629) (lf 7896107283534492270646) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 7305739405685070168100) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14026907785) (lf 3375481) (lf 14026907785) (lf 14026907785)) (node (lf 103915996881045) (lf 900818886352863262) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544200348022960848916) (lf 1117009263874277460) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 136905641205973) (lf 140753327489132) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 156136825651220) (lf 810740296400142376) (lf 156136825651220) (lf 156136825651220)) (node (lf 417835) (lf 9297969753449839362088) (lf 417835) (lf 417835)) (node (lf 14832804045) (lf 15838699628) (lf 14832804045) (lf 14832804045)) (lf 141303956185273)) (node (node (lf 8486285992611741450374) (lf 954863187500105782) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117111747322053) (lf 9150404811357684154414) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 140749300662284) (lf 7449927719) (lf 7449927719)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 117658683621440) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035945575462789314) (lf 9371909855430677545006) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047028777) (lf 8707745986390446866446) (lf 7047028777) (lf 7047028777))) (node (node (lf 1646729) (lf 3359055) (lf 1646729) (lf 1646729)) (node (lf 97318524477583) (lf 138551552344160) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898083468) (lf 1135017065582231616) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139654017630382) (lf 140749300875302) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 5704425477) (lf 3539327) (lf 5704425477) (lf 5704425477)) (node (lf 93696104730989123407757334) (lf 117653516058654) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12617996332616565440534) (lf 9127813128) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 66528440148023) (lf 1153049060304551992) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 29140078370853) (lf 94564442800163) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094074925) (lf 918826689403387944) (lf 4094074925) (lf 4094074925)) (node (lf 193520556818512) (lf 8560027915313891016712) (lf 193520556818512) (lf 193520556818512)) (lf 141304224719085))) (node (node (node (lf 4630585349) (lf 3326247) (lf 4630585349) (lf 4630585349)) (node (lf 8560081976655523119240) (lf 139648916504640) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12101532530700077023300) (lf 1116991671687970868) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7315742763) (lf 140749300727828) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887797121270128132100) (lf 3375457) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1466419) (lf 1116985074618007582) (lf 1466419) (lf 1466419)) (node (lf 663629) (lf 1144031961552699456) (lf 663629) (lf 663629)) (node (lf 16443662515) (lf 891813893100847160) (lf 16443662515) (lf 16443662515))) (node (node (lf 47830836371463) (lf 100060054863902) (lf 47830836371463) (lf 47830836371463)) (node (lf 66524279136309) (lf 1144026463994478622) (lf 66524279136309) (lf 66524279136309)) (node (lf 1007711) (lf 140748495478820) (lf 1007711) (lf 1007711)) (node (lf 136905775308983) (lf 1153049061109858372) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 125906229502117) (lf 819754091852234787) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309023) (lf 810742495222071340) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 140749300629512) (lf 1892547) (lf 1892547)) (lf 115457101795695841518534718))) (node (node (node (lf 1543577607) (lf 3424565) (lf 1543577607) (lf 1543577607)) (node (lf 8633859947400709554314) (lf 112161125564492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 1135006070466150452) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 792724804888477732) (lf 8389500973) (lf 8389500973))) (node (node (lf 3154370575) (lf 3457393) (lf 3154370575) (lf 3154370575)) (node (lf 31339638464533) (lf 819750793317302302) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 1117002666804510792) (lf 14295916691) (lf 14295916691)) (node (lf 112434676557187077582389332) (lf 13960085584) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12416376981) (lf 6442999838) (lf 12416376981) (lf 12416376981)) (node (lf 12416622761) (lf 7379472340983537303592) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956932425629850) (lf 891813889544077368) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1693419988264583272) (lf 9003074071839315427408) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 88859811120685952352403462) (lf 107214464090164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 918828888426643500) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 1153035862943596552) (lf 15906709733) (lf 15906709733)) (lf 17249042680))) (node (node (node (lf 7305658333200028598407) (lf 3506497) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6936768500368374268044) (lf 117654187327523) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947140) (lf 9371846809433940754486) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909419) (lf 1153022670682914852) (lf 909419) (lf 909419))) (node (node (lf 1450121) (lf 3539321) (lf 1450121) (lf 1450121)) (node (lf 9002857885867424759972) (lf 98962489376798) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 1135024762163822678) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461493) (lf 140753998577782) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 52228882882575) (lf 107213658521640) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548459) (lf 7527091329569755938856) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 16375570548) (lf 1826911) (lf 1826911)) (lf 1121531563521933496)) (node (node (lf 31338833174565) (lf 100066497658934) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377247941) (lf 963865983540789294) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040927463) (lf 129751768203276) (lf 16040927463) (lf 16040927463)) (lf 3178761)))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 1335431) (lf 1335431)) (node (lf 128104984289447) (lf 10939531328) (lf 128104984289447) (lf 128104984289447)) (node (lf 1035945575395639430) (lf 819754092523339828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108608430249) (lf 129751902421006) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2885787659) (lf 3391829) (lf 2885787659) (lf 2885787659)) (node (lf 131403384938639) (lf 139651063988320) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449747471) (lf 112156629106752) (lf 7449747471) (lf 7449747471)) (node (lf 7315726417) (lf 8707691956389057855526) (lf 7315726417) (lf 7315726417))) (node (node (lf 14295408787) (lf 116559171977283) (lf 14295408787) (lf 14295408787)) (node (lf 135801968418967) (lf 139646432968734) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 828747553117241358) (lf 135804116066455) (lf 135804116066455)) (node (lf 113039213253971786519461942) (lf 108864805060676) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 55528894341157) (lf 1116987276527599660) (lf 55528894341157) (lf 55528894341157)) (node (lf 8389107757) (lf 1116985074618466344) (lf 8389107757) (lf 8389107757)) (node (lf 827427) (lf 6789149491433807593480) (lf 827427) (lf 827427)) (lf 141304224653501))) (node (node (node (lf 4630683653) (lf 3244331) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 954873085252239432) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 7896107282434980642868) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 17181081620) (lf 15906726059) (lf 15906726059))) (node (node (lf 11610988677) (lf 3490145) (lf 11610988677) (lf 11610988677)) (node (lf 92487031301390908245950482) (lf 810742494416699422) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750395977) (lf 1135043453861691456) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 1071957878195994680) (lf 2007157) (lf 2007157))) (node (node (lf 10256777044238822162438) (lf 4496818206) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35737953542185) (lf 1144030862041055262) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810643) (lf 828753601303609382) (lf 1810643) (lf 1810643)) (node (lf 140204310323415) (lf 129755660517446) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8412490009117514285188) (lf 98960543318068) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341855) (lf 819749694476828716) (lf 8523341855) (lf 8523341855)) (node (lf 1925283) (lf 8781478916191355863048) (lf 1925283) (lf 1925283)) (lf 141304358887647))) (node (node (node (lf 2617368583) (lf 3506487) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 963886879429279828) (lf 59926403915789) (lf 59926403915789)) (node (lf 876619) (lf 900819985864589366) (lf 876619) (lf 876619)) (node (lf 139104127639757) (lf 1153012775078117412) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 95667109314694) (lf 3391859) (lf 95667109314694) (lf 95667109314694)) (node (lf 93089501971846011145191444) (lf 954858784151683102) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929188018558074372242) (lf 9372062992111659581512) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641320661) (lf 140751448440912) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1220745) (lf 136352529055774) (lf 1220745) (lf 1220745)) (node (lf 1116994424628740264) (lf 783718700582027304) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 8389402717) (lf 13154345028) (lf 8389402717) (lf 8389402717)) (node (lf 1693419988130267192) (lf 135255768875116) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 100616656707719) (lf 1144013272338382900) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630403) (lf 1116987273641721900) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 134149546344456) (lf 16443613413) (lf 16443613413)) (lf 3219847))) (node (node (node (lf 1188989884648439812) (lf 3195205) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8707709974640019669132) (lf 1117010363385823299) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 9150539923744552026166) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927727) (lf 129753378816036) (lf 7449927727) (lf 7449927727))) (node (node (lf 936845489046913160) (lf 3391869) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 9002857885867424645268) (lf 100059853537310) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364932) (lf 1144052852273938528) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040563618513076) (lf 7674737348549831868472) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1288081174635470862) (lf 92365419733032) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1564827) (lf 900812289283194920) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 1071984265065775208) (lf 6510338079) (lf 6510338079)) (lf 1040507)) (node (node (lf 57728185999399) (lf 1135007172595253302) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412634141899923931268) (lf 1144009971319963694) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 6789140487533087719438) (lf 16577847527) (lf 16577847527)) (lf 3178765)))) (node (node (node (node (lf 1597579) (lf 3473695) (lf 1597579) (lf 1597579)) (node (lf 97318121808009) (lf 136350381572160) (lf 97318121808009) (lf 97318121808009)) (node (lf 40136939708425) (lf 819754094670823476) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835670185) (lf 8707601874500905631764) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13624270987) (lf 3424599) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 783718697226534942) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7449665551) (lf 963886874261880896) (lf 7449665551) (lf 7449665551)) (node (lf 202317522337872) (lf 108862791794726) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 14295670933) (lf 107213926793246) (lf 14295670933) (lf 14295670933)) (node (lf 9076653869361651925158) (lf 1117002666804314142) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108003719927611542) (lf 747687708499165220) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204444672243) (lf 114362363281476) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 88255274414894044026257412) (lf 95661806960675) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091053) (lf 9372080988917983051816) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 828759097586679816) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9445872513900345000124))) (node (node (node (lf 11074117765) (lf 3506477) (lf 11074117765) (lf 11074117765)) (node (lf 3154468875) (lf 1117002671837872200) (lf 3154468875) (lf 3154468875)) (node (lf 128106595147913) (lf 9371846808334429126708) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 828759098526203926) (lf 1941613) (lf 1941613))) (node (node (lf 918828891447050372) (lf 3195235) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282388627) (lf 918828887084204062) (lf 12282388627) (lf 12282388627)) (node (lf 14027432137) (lf 9150503904843137646664) (lf 14027432137) (lf 14027432137)) (node (lf 68727329415253) (lf 936856486444400708) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12282159239) (lf 116559171977246) (lf 12282159239) (lf 12282159239)) (node (lf 11511056563710617616424) (lf 1144031961552699422) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1827027) (lf 140748629696550) (lf 1827027) (lf 1827027)) (node (lf 9372063017957968363734) (lf 17181491270) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 30239724216359) (lf 918833290969448500) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702584) (lf 918828887084367916) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 8781532959386884407304) (lf 1876069) (lf 1876069)) (lf 9445881521099734106302))) (node (node (node (lf 4765048839) (lf 3359035) (lf 4765048839) (lf 4765048839)) (node (lf 11068532865973856059404) (lf 116559172075604) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15772246155) (lf 100062001102902) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590573) (lf 1062946280089419812) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1450127) (lf 3252619) (lf 1450127) (lf 1450127)) (node (lf 101716973740197) (lf 1135002771930857502) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135158293) (lf 1117004865827766348) (lf 64327135158293) (lf 64327135158293)) (node (lf 134706483601589) (lf 1062977067220303976) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1269907) (lf 139648916504606) (lf 1269907) (lf 1269907)) (node (lf 1007677) (lf 7379508369780556333096) (lf 1007677) (lf 1007677)) (node (lf 761941) (lf 140750777180230) (lf 761941) (lf 761941)) (node (lf 136905775456441) (lf 1153051262549065832) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 127005338427527) (lf 100060054945846) (lf 127005338427527) (lf 127005338427527)) (node (lf 46734412161093) (lf 810743594733699118) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 1153049057083326472) (lf 16443547813) (lf 16443547813)) (lf 3318163))) (node (node (node (lf 1188989886728839172) (lf 3227975) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 61026049777679) (lf 1144031961552699459) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323533) (lf 1144014369366736950) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735143) (lf 1153051257985663012) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013723795) (lf 3506557) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 963870381587218462) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002017000365523092) (lf 96767426232328) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298276040562678857908) (lf 8560226100085774745656) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 319523) (lf 878297596391964716) (lf 319523) (lf 319523)) (node (lf 2056363) (lf 92365419708456) (lf 2056363) (lf 2056363)) (node (lf 1040479) (lf 8559928836122088685576) (lf 1040479) (lf 1040479)) (lf 2089211)) (node (node (lf 57727112224777) (lf 109964249595968) (lf 57727112224777) (lf 57727112224777)) (node (lf 5839069255) (lf 9371846805035894243374) (lf 5839069255) (lf 5839069255)) (node (lf 16577781927) (lf 792724803412082702) (lf 16577781927) (lf 16577781927)) (lf 3178773))))))
set_option maxRecDepth 524288 in
private def p36717 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42a61bc82988b2f00f409145938b2e164c853c2fb0399428e1ea8041214542962fa862280ff05fc03f488181f204da290c5211101428e24183f6a137174c84d50a18e3e16f218cc6af07050c5618a83190705427e21c862491cb219447247f58bd20f3c3fa850b11021c7445688e2a13b17c431141e9830e07a246dc8f111b51c6e38d8076817f006c05f468982fe014403fc5eb0d1101f63198666800301f4000807ea13710e431050998c661a2a84bc5ef0d1541c67d9881a90ef09341c1471ba0e221da38bc71b0b321c5a84ac5f5042e188a849c17f0bda0732290c8ad1059147e28f853f0a4140460369010a123132c28e508f8d5617742de4f9787aa3e5a3fac5e90a161022192c8ad0fe90c8e19183730649170e0be85c28ff7237c3fd475b8d561d6c3a1440f87ae103a17bc8c9101104860d3812105e70bdc1b682f29fef3de40ba48bf80da3fda389c59f0e2622fc47988dc976b0e341c38389176914ee29d853507761f02846c72910091bfe0c2803f03651be61d4857720a519ae37f85a50df119a633585a30cd1422e47e883d91a220f2844c6c50d923292843c239050d42162f081ba89df13bc2a748f7850e23dc47c88429dab1aac37b4ed387720c72768ced31daa1a4476841eb8bfe07aa431c90f06d221cc43150838616242442ac8eb10a942062fb87b10e8141fe26686b491b323cc46c503fa07e3b6283ec189048e00927adc7b90f991a2617e81cc85270a4c3dc86889e0f3d6c3a68f06a0f70f3c02f8408a0f30ae41c150778abe139283ac1870bf616f2839c68f0fdd209e413907191e61fc244cc8eb11313e2e3ba8f8aa0df17bc311506d82fa3fbc0cf506b874e0f023f1c8f70fc623a6458858a8fcb1f9447443e1879a0f82834c53d0a9a121a0cdc17d03351e1e3ba8786a0cf1dd41c98786a0cb17bc31046ad8f021ab42a745c3859e170c01a819ca0c71bc43cf506188a215542385053a0a6162a82fc56707ce121a82ec77f0b0a1cec3e0505b8766033c0bb502d874e40b282cc6ed0db616f282bc3970ca61e2a82ac58d20a70f14828c8b7117221ba827c5530b0d41363be85690dc61e8a825c5610c9a3e2a824c511113f227c40e47a18ad61e82823c77d0f3e1e8435585d70b790fd602283f48faf1fc43eac0090fae1f52822c77f0e3e1f0429f86b4a08716343d690419eee22ba81fceb10e963b6a81ec3bd0f8940ee2ea82110c4940e62e1819aa06f0d343b8480587761efa3efc7df100940d62e88622a0670b041c150318dd61dba3f6c7ed02e540be15c831ea05b0e341e24f499dfa3d0c3a58f48a057228442d502987123dca3e2c77f0f892176464885ca04f0f540c2804700494096265854ea04710e4146480191e62002810c5e1008e0fda43cc8ad10f122864798826851b17cc80f40a182c20282145c28d05160e0a40cc8a1103110461eb8410a03f0f5c209501d8bf2180414d501187ae404280dc2e30bbe1abc37e500ba016206280cc66d053d405e25190158fce207a3f6c7ed1031404e7fd88f4a0231804209500f8bfe07a2806c18703d5402e48288aea013045c08e8024a00f159c27c488f8ae6156425187ed111d105e1eb8416a00b3fc42c6500387ae180420b5001830e18040f54fff8cda1a727fec7c71965171e26584fe8b8317042e34ffb920a223a401c8c91005214635586f48fd71fac4284ff98efa1e827fbc60103d13fd6457889d920a2272448cfb311611f9e3f38890907723e441d47ed8fda3fce457858c9fe33e1c45848a1920a23d244fc7e5113d215e45088b910ad3fbe43c88ad10513fb62b5848c9fd718fc3504fe9909e23ac40845c78b8e1a827f3c8b1101f1f8c40781668f7f1dfc3df4fe587560ed45f44fe38d8a0e4c3c44fe18c1a063c72e4fdf8c661992481c9030d393f7642788eb11f53f6e122829a8c5717c431046298c5216843154fd98b5a16cc3434fd78b42168c3434fd58fd223fa7e9c0a30c7e3efa481c903120a232a7e8c3b715f13f3e09083f10a013f367d2864f11fa1a74467c7e7119d3e961ca8fa49f973ddc47a4fc99f0e3ee27e3c7770afe19e43d34fb987223ee27e2c3271f870de41514fc18312062c1c14fbf848a09d27b9c7770cf23dca7dec77d073e19843d14fbb8c1a1a7a7ccc7751f313ee63ba85650d8a1e227dbc3a51f353ed64348fb391f2203a41acf9d078111fe1cd8245054a06847d8847f04e11f4e3e9883504853ec60d0839b04dd3ebe434884d91f221327d6c3d907b6153a7d5c4c509d13ea6262851085bf0b7c7d04f899f121a827d3c1070d6e13ea7d2c5650c9e1e2a7d1c2b91f4309141cd83829f3f15940b34f9d9f0e21a27cdc2b106153e662b287889f2f17741fc482b904a1a3e478882a8d1b1a342d5868e9f2b219c1e04f93921e3e461e088718fd621c245ec7d3117a167a422c8d11089210648288409f1f132c27d4f8d834e08c27c5c69d0f163e264668f8791f223da7bec7771ef93e161d483c51f0705dc7c0c8671eff241440c4f7d8b0219e41db87ad1ef705dc7bcc90d104322e44104f77920a240a7bac39b04e13dce1d5857f0f5a3dc61e288159206241443347e98fd220527b7c4b5079315cc2c643c787920d641e34f6d8ab20e2c0b34f6b8aee0ea40ba4f698cfa1a7a2c8c45b0909163e2c885250b1d3d9e31e837d0a9d) (ReplayFast.packedGroup 6 0x1e228b6c855103945ae2fd81e4a2d312bc7b451679eee1eb28b2c2bf22c7133c082516183e23a228afc1db22bb035414c515b902e226a8acc87111dd455e33c87aca2ab1c1c3d551538b02033c0bc51518c1a1a828a7c3990aca18fc3c5514d834245248a5c78f04e145260d082eea28f233c34f51458996146a8a1c6c90ea5450635b82f0a27f1144252513d80ca0092481c67b120544ee4458586a27302ec13a490392061eb2845d08b04b544de1db8f7b0f5544d60c6826ea2671a043d64fdd9fba0b6a898c9071f0e21ca897c37904e144b626584f6a25715743618788a25314b423951278d863e62892c7110f55448e1d891218e121eaa88fc2b110bd44762fa81e4a2372224409511990ca23fa88bc5df03694456230854ea22723f44448472a22309bc1248662a21f010c0d9510d824a1c04190510b83a20a62884c5d50369441e0358410a20b175446bc03b036d10fe21f88d6a13f174c84f427fa1ea0b4413f41cb8bda072a85ac6fb0dea0ae485a51038ec2188a1f1c4e307c522fe2d688be8bc3219c1e2447d8bc211f2880c6af058943fe0dc81e71f4607a287ec5e1008e0fea87dc5b30b461bea10ec21d05ca06e223ec04707f111062e9844108f913d602284f488fb010423e50d78422435a1fbc5d307ed408e0369022a1eb0b4487a50f98ba21d843104325864a01d2146c06b051943de2e683e0a1eb172c0ce50f3823e0bc2878c45b0c7941ce15c8320a05700a403a427fa0560d0203cc5e700a209fc03c9073039543be03490d687ef10e41fb46018c02079a876c7d121d71fdc05750e9806e0b3c0ce41cd80b60bec0e650e78bbe06e2872c2b907720c82871c5350a3943861cd8fbea1bf02ec24450dd823e3e3a86dc13d020943662ea81b6a1af17d42ea90d583d2079c0dc8fa3036d434e2f081b8a1a30dd413a44138bc206da031c0630825123e01d81b28913122429c848e8e7f1ec439f413581f204d2867c6d50b79433640b8168a197162c864c7db1161431e15c82eca18b17fc0f350c385824172853c24d0b79423e3ae8e64a10b3f5c83750638bde173c311506187760e0a82bc05b214d412e09487d0a073046408243e38b920f8a42ec85d00113f3e7e782a29fc717c43ac88e49f9f0de418e48f191e239627e6c5671f8b13e42a284869f2f02543ea44f589ea3e5a7dbc06308213326664813118d5235e03188d69f4b17bc3124d2788ba0282692cd251a4e153a7b3c3b91f8924161bc8326905b1f7441648f98b9e1892290c521210923ce2ec83f68e7f3f6439f48f19cba07dc72748eb852223862fd81e691bf200c00444158c02105246bc5f3082923462ac858a91931dd482548c58eea3f323fac05d0fe9230e3c18f6688fb0f5423e407f85fa01fa2c9c05b0b2523061ea908e917305f481c48b78eea415a456c77d20c522ae25690609153159c7e7478d8eea1e320cfc17d033d06660be8198833b05f40ce43e5879a0f92453c32b1f6d073e0bf81ce88130f3c20441cb82fe072a3d4c7770f511ebe3bb87ae8f571ddc3d547a78eee1e9a452c7751f4921ce3ba8fe28f131dd43c4478b8eea1e2a3d6c7770f59208e4398822902f21cc40b4837917220da445c8b9116d219645c888a8fc321943f047dd915a1f72405c8ad101522264688888910b2344442483391a220ca427c8eb109d1aa647c86a88fb723e43ed436991f20da2443c8f9110d18c64828630909324144244853920a214a449c8c911c1090e46f82428ff323cc3fc47d191e21f42354c8d70d5118c646286308b3f230c2cf48619182167a299c8ab0a6521264528532906f22a429947db914e14ca264c89309910da64308368856f212415b4243906e090a004c7db00111f663ec80088fa31f4400447dd8fba00223f0c7e10011424e2d98664a10b017c849507f830a421282ec78120fd1e863be87a0a0b7160482d45c383fa170a1fac3d507e940ee2fa903a820b057c08246b58f021ad2127c189049d1ef63bf87bc8f831dfc3e047c38efe1f0a0f3c18703cd07960c381e488c30f6423041bb830a06ea0dcc185037106d60c281b4836f06140db41e3830e078a1fdc3d507f518f63c1863c8f3f1df43cf479d8efa1e723cdc77d0f3510561eb8414858b062c16244d787b6135a0d9c18503651e8e3be87a29f330e647cc43f787aa0fda1f9c3d507e50c6e034831a8a2f17f428b502187764172800c06d20013ef61ea9020901315ac7de447d88fa0fda3fec37906ea0c7a13cc4cb0a3109ce139836f04f104e609c80d1101223243fe50c180c6407a85fc5f9203d42f63198662a14717648514fa387723e8a417c865105d429e0fb90a6a1771174245473f8bee1cfa807c58520790c6e0c3831b201d42e627290b79162225e47c889689e73ed41df44ef89e613ba1f1c3cd07c507360bf81cca14f05fc2f290a6a16b0e741c1473f8f621cfa0f5c069030e0c6c0f550b3805601ea858c067082d400e03690028a2f0f5c0358517082942be2b384fa80ff07d402885eb0e9201fa821c5752085231e47988c690bf241442f8368a13717cc84d48e58d561cfa03ec5cf00f922fe2d9868a88270f5c2f9843f08251c660c388be80ff01fc352871911ca20ba280c72f064513f627e85370a0121fe397851e87f30f541fc47fb8ff621fa856c5a30d1542ae2a285410a31)) (q (ReplayFast.packedGroup 6 0x11e4240854e861b175c91e40bf861e0d84186403d807a02fc2cb4d0785aa0672682c3e7089933fe371879e99fb089c84e45cd8b9a00e41f08fef033533ee2e690e888f71cec2914437886e11ea475d0050f1511ee23d8fbc85cb0b946a3471b8ece188a21ecd311a4207c467f42e59aca0b94682843d0e36348c21e871b24ce33ec3b383770a8633f4475866d0f8a1f3238dc3770a8633f4475866d0f8a10f42e781ed06fa0dc429e91bd04d2010c01f8cf91a0e1c6c68486230ece0ab43cf82a30cd2038c8344d098b9e0dc429e85ab0cca1e7c3b387cc9a0f173c13481b5237a33e401f8d070b56199433386e520d212fc3144d078b9e09a40da91bd19f200fc47c86230dca19a425f906899fb10f42e7926703da17c484e862319f61d648de80430e3523ae21e926703da150c1bb8d690c6617bc83188eb19f61d9c91f48eb8bde18cc2e7837106f606148de82690086004c0da8665248a482c178443d887a07b46b485f511d60a4400c80692492079221ec1ed24de498468391bd007e33e40058cfd20d210f468c849f1ab5341e2e781ed0bea188c9308d051a0e4274684806d0e321cbc20b4d098a9a150c29e85491a11341e694854303da17d42a48d0700da1c6420b81430a39341e0f68d0503f6173c2fa862324c2341c3b38d5f0b9e07b42fa86231a0a49840fd8d070ece127c68d4d099a0e07ec68a849f1a49341e68b849f1a9934169338d0c99f3011c8de471ba4ce07b41b8837b19f60bc4134910885cb499c1728d0d1ac207e469c42e59aca33e42ed81ed04d2341417291bd008e010c013926724c2343468c804d1ac235546b6925d0e36347267cd26703da344468f926119f2341c4758d1301ea125c6844d07a4ce344468f926100da03d46838cf90926342268fcd6103fe34a2682d2671a1a35841008d5099fb09a42ed922d0cd133ee68f8cfb19fa07bc6824d239a5e07c469f4d119a5649c46884d1f9a4607ec0fa8d1e9a4734dc0f88d229a5749cc69e81f11a5549ce0fc81ff1a3d49c667e81f319f549be2fa88f8a13b1d7c84e526d8bee1a2a8dec269237908762ef821ca13f17cc84f526b8baa0884312526982be05840c3806d004949861479260a4cf03bc6a35265883201da931c58302ed49860b0806501ad497e2b283990f1549762158d548c0301b43005259a4b2096a92dc5650f15496641e886ca4af15948bc525587160ea4929d05b1f2b3dfc7ca48df91be044a924c6330bf60ddc1bd85cf2492418c83a8723064149463938518a49f0d340a1872f0641425e3199096a49b1f1c3cf524b8daa1ad2924c18704324912923c14302b949162e7837b0a9218cc83185bd0eca1d7c35a5243a0a23dba68ec3e31a3948b61b8837b0bea08443119109245a07a43728043068e0bc2920c7f100e948fe3e08686a47b18cc83a523b87aa0f5c2245239835a09ba91bc4190c4941b683683e0a46b013c03a4325864a20a2919c05300e948c62bb91fa9103013c440522f8bea079a916c15f02c206dc0c285a7004948ae1d483c2a03f407c21dc43b087208ba456c569073a22b2172c2e5036948a60568168a44f07441a48232a44b047c911c34f02b948862ec85d709ed487e1d28307243b0f0c90dc85510d548663c192178c72153a90ac189030e0a62909c5750eee15643ed5211899613e2907c24b053d48362aa8472a4171b7437785bca41315d489090410b15481e38286bb0ea548162d685a10df5480e22684450be6105a890c3b122414806448858ca3ff402c2c751fd8a8a150428e51fb82ee0986805858a84bb09841ae825ca3f315d42bb8b16906f1dd441b51f79eee46428fac603045d47ce1aa82a923dd45761b7836b03a645728f8c6030edd47be0e9822aa3db0d240eb822aa3d70ef4150c7270b0a1f0214ec2a106ea0a728f4c5850e4e14728f3c4c5109147960e88322906f20dc3c551c38e76470a8f1d1e318760ccc60c51e386720cac63551e18cd63bb28efc7010f8147760e887fd0535476e2ea81baa2870ce48a151d98e0e3ea28ebc3bd0f85475636283970c9e1e1c47d88fd109e20f48d851d3902a1eaa109c29f04260a8a8e8c5ff03c9473e2ab8872a39b134c08251cb80ca078a8e4c2390ca202b412f51c78472033c14351c58cf647028e1c143064147061db85830f5946fe3068ee285bb0e3c0c7833b05b946f62ed81b6a283041c8a051bb8ac21e2a431c7770e120ac443187aaa033030480c51b990be20e412d51b3a3660a1a8dbc5db036946d639487c0a367208442351b1831e096c1b382d8a35f074414d51ad85620cbc16c51ab90820a1a8d4c1b50bbe176c3d151218aea44828d3c23904bd46967bb9156916f158445b4fdd8d9a3f72239c45108e5468e0ed8ed2a3431f7443051558af645528cfc6b71f3146761d587aaa2af15fc8ab519b9202449a786c2f9037e0cd474a916b1e1946661c986cd0f11465e2c388ed911623b28cac1a105760bb28c6c0b72319464e12282a7077a0a7a8c8c581076e455a8c7c337078146360588024a31703540a4518985560684115518785720bc28c2c5410915460e2ec83f8906f20dc47f5181906a1e228bfc2db0fd6226a8bec701024a0c8a8bdc583224545e61e091779f3a1e2a8bac64d08a21e2c88cd11908dd45ce228846ea2e3047c27d516f837a0c227eec3931fba) (q (ReplayFast.packedGroup 6 0x4d7a9bdc70f098a34962be8d24a2c3091415282709cbb4dec72e91611b514dee9bd81f903fe393a9c1c13f23454e061bc82e304e14dfe75b8eb50d223aca9becdaf1d1e07c4732537b9b1607cc6ca404187f643f4020826ea6f316bc2da8686a6ef0e6c377865f0f394c16380812526094dd633691c0a6e70bb49b8d371102e24048cf5371820e4dbe1cc8f9e8fb3134439086d92555090e12187d8a6db0544723536b8e821c247775369a01e16143e791d69fef0edc2c18ff723814d867bf9360a34b0ec48d25347876e4d1a9b3c3b122ad4be61cc92f8a6cb0ae418e535381464d4a97dc3990aca4bea9b1c9010f1935163a187b3228934d640d81749a07351469a81f51a054d862b283990736203447a8f9f1a12467c3c5810701460bc431f837904e94d7e2f887c4a68304949ab4d7f86f209ba6bed3411b3935ee6bd8d7d03fa35fa9aec62320de17c43df519b87323e7c40b919aa63f19b498f535b8c161a7a9acc57d076e34dc0988ff685c30b841c15357820e05729aace9d1b3a07ec72b53538fd234229a8c2b90e520c7a9a7c0c11ef94d1e12282991fb60304336934724c54d360d78d12a6970a7c14c85fb269301840f44311a2da0c429a3cf7923814a661de9298a68b1584235878aa687474480081e300d2147a9a0cd9303e6377a997c2b925e63e8c3c0932ea67f159c7c7530fa61e31f299ec38d0f114cee39d87c4a67304940ba53378e02353299ac20f02b94cce2928166a663157c0b3532f85723e8c1dc878322b94cb61c58f72a657153431e53298dd64c9e08f82f280fb01f43b953258d0a40f294cc6850d064a62991c7c70e5214ec3cf53218dd206a4179531f8e021f1298ec57d1f094c6e0d382f2a63318fc3c7825b031a0bba98bc6f122e14c561578d3ca6274af44334d5b8716356a988c11b05d94c3e5cc81bf18254c368fe848aa26715fc899530b87fe3b22984c7190a3d4c1e0a0840d0a3d4c167fb8d4ca60735348868174a60314dc2a2848ca5ff063417952fd83164a7280cd1c12032498a97dc78b1faa342297ccf871f661594684878b25ef028c31f90e0a30b14d48c252f58f0609241c152f3873606bc37482eea5e334bc7c852ef871a4b22976c70123e14bae1998ebaa5d34b2c7cf52e790d20f12972c1af0dd20bca971c13125c315f496fc3bf25bb3e040ba52db82be0aec7d052d98aca0e640b38fd51f314b5e41e8812a59f4b5c9678b96a5af0cf41988c7aa5ab3ecc1cd925ca5a70f9c90841e780d2079a968c6f505e14b3e1998b70a59b0de414d52cb9f6a0f12964cf7f0bc14b1e17992c5882613f2961c12502b94b061d383a915b54afe3198270a1b3187c86c52bd9efe416a95dd19f0ee542b62d090aca4bb49741bc8d3ea4bb497413a52b9857234fa95bc33316014ad61bc836f06fa429a959c37906de0bba958c1a9012608d2957c61f0ee54ab62ae878ca5570af435a529b8c324a6a954c2ef05e2010c0db52a793e60e941e252a5932226542de52a38c9e2f3a950c2bd0db2411294fc78b245b48b4480500f8e4e403a94ec2bb004925e64f9833112f14a6e374876ea5330e6c7d08fc1057a16f294bc56707ce47b427b51b3a0b60ecc8d952959efe05da329c3970ac2194c3c588ff0fd2357a93bc73924ed4a4e20b844a849f116c22e824ea5230ef43bf87390e66429e7e090a707054a3e1578379061206f4151528d87520e945805287874e4a1a945c06503d14a2611b8276a50f0e945f25285857a0e0a941c13102e1219643282f4a50301041fd527f80c2078a16fc2450736351c16f826ea4fb16040bb527b8aba193c3c552798d0a16f293bc7330b7949d6336869ea4e714fc3e25271899a13da937c24921e149a61d28834a4cf3e64930c1070d6e13f292ec0a31a1149262be8176a48b0ea40bb523f8d0643c2916c871078948a6098920d8afa05d28f6c5450909475608384fca37719348dd51c3823e13f28dec1a9046946663368282a2e30f9c27e515d8b7a1cb40ee831e90cb0de413b472d8e461cb42de483f90ca20fa8a4c1a10469240e1da8902a0871ddc82150ef842243ba8a0c3b5226544f62b88fa89a0f172c68351378776470a897c08523d94496256920ca21700ac91a51058676475287bc583226d43a61cd91488c631dec31844c987a6132215bc183056d1aa63bc86a88fa706043e942438302090a6b4c2a51ad1428e1ca8d5e9a9b160c6a64d37876234da68bc39d1a2d34261cc8d08a14300e487b507f842e49ba0e5c05f039541a6154915ca0cf15748cc43e3806e0f8a783c83520cd3c1678387470e963c12824c3d724d1104e0238412a083088c882441580da10527f7c04720fd3f468c88d6da0823dba6b4c3bd0d0a07547ed4d658aaa358625d858c9abf158c9144d5b8ac60f0c7da92289aa33ef4851826e9a9b0edc3d54d3f873215947d98f8702ce45047cc4d3d873a047c37882f09a7307447694d378af64492698c389077d34be2c18f7f1eee05d417f87aa9a5715d42c54d298ae22342692d04902e9348e1ba836b055609c246fc0950062237a690c3b11fa1347e2c58d1da0821eaa68dc3b92215346637591709a2f1b943ce4d1586f20db40d08270813b0a6c14f809d2279344e1cd912f05dd34361c6912a9a1315940b445978e4e1db2240c6610f4111e639290a0861f) (ReplayFast.packedGroup 6 0x37e2704cdf71c1207fc6bd54c38cbe1b843ce54c1831e3962a5fc58523ad52f61a781a7011608aaa5dc6b1058945b61d7916ca97315a427b54b787be3c8aa0cc13b283152d637590f29a6f04c469b54b383f23a3aa58c6b727d10a261dc8288a95f445c8db86ff1fde443c9ec54ad8d863122a55c6b705b152a60ee8322a92b0ac49f451f5870e52548fa45e58bca179c34d54a7860a05d2a52cbe106562f92a51c38d0f15528639084d10a31527e3808752a93b0ebc1db8c7ea93708e41c78368a60b0ee40e883b70b0634e4982831e8f0f3e1c3c3949990760da4165825aa5474a8c670865117b14a8e32692a2a92f2dc48bd8b9489030e7c2405495837a486a357c6af24f1486e15883a5279a486c1845493873e1b543cf54919f024f32a47c39f0705500619c9400a7fb4fc440d4f9fa7fa3e7a453c32b114d47d619c83c510d61f947d791f50ea1523613786330bb6198a9f4c39127d24feaa45c8090cc21ec439b926f20b1522633b86050d3d521e3878752813f027c23054858e4e4242a41c7290f89520619583bea8ff1b24674547d8c7e09ca88fc3ad223d51ee08384fea8f31cec84854779fa621a2a3ac6b309a60b12873d0e70f395106a208c2d2886307aa20d47528865102a3accb1065e317aa39c2c1063d4d1e1dc9346a8e30ac416c546fa2f633baa36c2a503a251ae1dc8fda9f270eac7c944d589aa1ad290fc2b10656487a77bc3ff1ded51a63c082c30705519e2dc8023058951967bf8f772031518e30f8d04a88f0e1ca23546187160f12a2fc6e3101150867cf8f99020e50827d7c2b106563ebaa2ecfb327f5516e1958c7ca8b30e4c8dd5457a7f63f5483354559f6a4feaa29c399120e243c7c8d3f11f2151463978770a89f4fc4434544d8d1a3baa67fc56919fd512e33c867d18294fa608893e8817b068c05e8272a8930afc19054478756511619c83c2a2df1c248b7544386560ccc62641cb879e072aa20c33918f550fe3058750a87b024c0ae543b84aa217aa18c56b286150e62be8cf0a86f1b8c3b6516f87620cbc15885831a9a43dc4318909018208dc42a916f053150d631f94338d6e1e8aa18c65d0dc21e6a99dc3bb2675433e2b587a10f3e195c32e90cea85f1af4363859ea85b044436482daa8574fec5e8542986da0c82a13c6e30ee5509626284e6a7631b8c3cd52d79ee630526afd1a725ae357a164c2c904b120b60e88d1b053a0de49d841cb80be20b40e554238c3e08caa0dd41b1a35508635b8f8ea59b05cc09291e51a721ec4966541f9036416aa0ec1bd01820a62a0dc3791a714fc61cc93f0a8330afc69c52bb9f0e4aeaa0bc3a71a61505626784cd0589504e0608d1aa1071c048b74d3787621c448418d36a823042408687e086270c4c14c540f857e0e0aa06c6d720b90a267bf8f7726060de480c428585120d8c142540b8e5e050c28086010a3d50261f793d88b5b174431185ad0ded4f0e2ea82729bf307ec6fc521da786151482f51a5a34a23d2453d21d114d501e37386d724f150162e886fca80717d49455401877e3e747dc53ff8c5e090a9fec2d51f314fee1c8855f0222059a7eec56502223f72914c86927993f4e1cc85651f663e1c7e94de5831e379437f8e58a0330edc80c517b875e48a27e9cd091fa61e2a898c565226245ea9fcc6c51e29389616a8e24a7ef07fc78753f5808e434a9f9c811109f213c16b53f19f663e1c7cf82d31f3145b6098857d061645b40ba4faf877e3ebc16c4e0b85223bec705849f1e254fbe0518488a7db0e349c8d391077d4fae9f58c1f066e317a9f5c32d066230b29f4cfe905b54f9e37385bc9b33028c2b283991b323422873c27504e200fc87353e587b60f5427b53e38756455a9f0c38904b549e63419278a5530e7495487a2a7bf0bc402182eea623069c98853dd8b060edc0ba53db873a1bc42b487a29a5f0edc6975263876e498a9ecc567091a151427f53d78cf22a5a9ead3b500760bb29e9d30310cd4f467bb917a8deb174437a85ad0c4536760fb8d9ca79f102c22553cd874a0efa9aec5cf26b94f2e9ae93c98baa174417951238786205489153c78cda030414e45b38b6616ac3a153c589964f0e1f39006a783175c33253bfa3ae1efc2c293bd8bfe1d0a7c9cf930f594ec63d893b0a77706240c3829a8f573de43d553b9919e1a6a9dbceb51cb2095c6f24f7ba3820edc2c18f7aa76b0bb49cf81b6a767176c33248778f0621da9d8c295063d4ebe265856707ce13da3a3c74706114eb62e78623274f16ac33253759eee4dd43bb83af1efe3ddc93193a70182217c11b829ea75707a40348298a7530de414f53a78762160c6a6830302e94a163c0928483d30a7c14c85fb03d149361ce86e5249940962b39024a74b180c35051f5831a47d29d1c389078946660de9198a7431c043a74a4f949e294c01253038b060edc7bf8f77260546d61dd91b4a73f0bb42ef82f0a73b08e49c5478d8ac219343c652a985de176c954539b849e0e0a9ccd2d704bd4e5e2ed8fdea637046c98d539587560f120e2c1c7038a4682899c3b522654e4e3948320a7233e747cc44858ace12129c7c60b0d414e3639d9072a71719f48d95389a57a20329c3c70f098a04c428847d7857244da03dc7d700f54d8e0fe8e889b33205c9b14d899b2e36240fe8d98a70b160494a535f8bde)))) (q (q (ReplayFast.packedGroup 6 0x22f433987a88b9b2db41958ef51e2239bc326864f0b9910fe165875d0be21d643af86190baa173c2e9861b20da3a042df83371d763bd478a8f111cde0f34360864d0c8205f48508875117a290c74e81c3087e140c6334a43a5161c6470591d0887f07c42f68db9087e3bea165c7290e5e1d742f887590ebe18642ea85cf0ba6186c8368e810e020b2c61f91d3186d0b2e30c87290e5e0be43ae85f10eb21d7c2ea85cf0ba6186c8368e81071a1dd43808cc3171a319c5228a4316460cdc1d4857d078e3bd478a8f111cde219c434864d032a0b2c7bf90a106d205d40bb8875013604bc8254cc387563c4c27e8cc29e27041c7894cc3a3a6330c7b2c55d0d9a48b2789c3ab25d13a0661295810e52168c2df8f1319223f5c33c8e8105a23d92789cc9113fa27ec77a8f151e2239bc360864d0c82428443a88bd0ce61a1c789558196ee309462b832d1e1141b6ac092b31eb219343278c85177a0e6c05d827680733bd47888e6f0c9a193c01c906cab030bcc0839581074a4ba61c692e8ab0b4b2c7b65581ab02155c7b695839f6633364588f6e98cf319c39787291999319e633872718dd560663482b91eb24bcc3278bcca3a70eac2bd91d321b555fe79f85170e32393417d8ea6aafb1d7c3ae8f08aaf73ecc9b755798aea44ec8ce5577a4023db2a2ad455077d3bf673a8dc703f63bf2abac5450a7213da72ace551b2236d40f78d9a9cab55d40fd81f51ca955d673581f11d2d3ab62b384f69cff3c4473f81ef1d5955ce07a80e909113c1e1c3864f1e0d55c62b285871fe23e62ab7c60d066a1d5aab6c38d1a56546445888bb1f0e21c499e8749078543ce15c834521e545de1c6864f22ee4e8aab5c6e52a7955a634e9567919e22d2ab2d4e510dd558e1de87beaac30ce4a9b555f8cae43c2aaec65d0dda1e8a8aac3b722a954ce1c39444a987033c9c54ec38722059a704c065245d35ee6bd8e089d7b0ed4a8c442b9d8610ac2128ebca6a30d1c9a853878afa4e1a957c355255d4c5e08f9316a8330e2ca9953bb873e530a941c3af25054c6e1a49418a47f0d3c98d4d07849a48fa26ac0351a0d0b0e16184d4813b4eec04e4837871a20da786c27b1e19218e1d88862a29b0e6c8a651b1871e46c2475c55711d5556e1d88be2aa970e2caa5546982be51a2aacc8b11a514d362e8934caaaf1cbc28c51678aea459c2c55501a72a5404aaacdbb084e3742aa9c39502d121fe0a1887ea58b047c37592c5265154ce1ca9532aaa306b4830532986a64ca2aa7cbcb24122edaaa6d0a3176d552e279816889a7045426955498aea15dc2b88b3e9a3f15dc1db8d1eaa8f22c42c65281a0161632241c48325013b0e761841f1d95549e9ca9526aa8b0e2c82a55279b76549c6e855439b52368420e8da2aa83151429c84faaa7f0e540b3553d873a1e8a89dd13b1219347668e858ca2cf459c457553b86e60dac17755398aea0eac82a55378b1e54d682883c6aa570614a95553387322f2281cc4cf207154c62158f1e84cf11f41338488aa5f028ca96c38b02d14e569ca8f25083e3cd2a95c18904e154a69ca8dbb2a4f10746e15395884a10ac78b4c018aaa154c60050db871a4e52269c4d321b55496194815caa47050c9b243f59f7a0fcc1fa85dd05e554862e885d505dd547e384871119553e067c093a2a7030e6c9c0551d85760522a8dc39d24161e8aa8cc5751a3d545e1c5922aaa0b0614a8247ed8aee1fb2a8acb0b2a27428c55d55118172009281cc2bb2071543e2ed88d6a1b70aec86d42618aee09840b9550d87520f12a85c89709c9542664c90a3178d541e631917b195954160c3822aaa073ecc85155019e623d0c2128dc6a9db17641f952818bb24a02a74d4e929da2abc1998aa2a9ff0eec3999472a0c3046c024500ba01605d27c1c57704c205d274ac3a91f0536ce93b87c49b1f1dfc15c90609b1b15c42c54d899b1e36cc6c681f303fe36226d9cd8f040207dc6c44d8d9b1a07e47284d8f9b1e36cc0f781fb1b1136ce74a81f11b65363e7348e5303ea363aa7ec37906de0bd2a7dc39b035e17441388d1306f2056417a54f9a9f23a1474482011b2953e6a7c8da903ee367aa7cc1f903ea3acaa7bcbef22f62f8a94ecfc1253a0e0aa7acf9d078d53ce2bb858ca45b0e34916933c906b34341c68834a9e315dc1d494ef8b1a402c0bb54ed867a0cc458154eb874a0c227cacf9502ed53a65528b13066a2bdaa73cab906662b1a680cd0110bd47ee2bb83a923f54b469cf92d0a9cb222c2c754e38ae214323a1c5b90b5e1d0a80ccf771efe091415383b92031519e1a6808d0c2a519aa70d3fb20e245eaa67c3b3299d4f9e36b93e6a9bf12e49c754dda146536e7da93a2a76315a49d854d987560ea45a24d5f815a19446af54d7a2f6312a9dcd3b91215535611c82829c3b063c70e51b98c9e46e2a69c18f1cc953462b490590f3d51f608893f327f5496e1cc8fb31f0e342492d80a328f94fa636493e8a99f3dfc429885f02e209f41834fcb9f961e2aa66c13f03b60c8aa65c33d1d75530619b94c0a95b173c2eb876aa8cf076411946afa8ce1aba7efc5cf1fbd51fea56947f189d52b636294aca9930d2c0e887fd1a35531e034900ca7d74fac5b88b6306562dfaa2dd45b189d4c861a89320914f0e9445354c58b0a1f0a6fcc337067632c26bdcd7b0402) (ReplayFast.packedGroup 6 0x1f4406591fa890b12a423f858f11623e1c2b9925f0c7e0e648959457090a26744d6835301ea4b5428a897e890b12a423f858f115e22ec4388f7f20b640b449c447f890a515c1e489cf01d603d4078847f0a5923362b2911924bd14b60098023003e006452787850b6a16bc2d385b907aa1934331852d1bd636cc05692a488ff03c407a80e101d612a41e487850b6a16bc2d383d70b720f54296847f254a199432788a51b7a3c6470788fd084a127c467869888ff16bc2da84a907920f5c1ea847f034236cc4d5868b24b618fc33e8f1b119a1a642128dbe8a5b169c2d7841907ae0f54312842a890b12a41cc8c3710d222c42c789512a1a286a1e4ca35198614b41e4848514c630dc4668c670f0a16d42d383d700460064009801f097e03c40708a4f0cc648ec3268f370c06385c24f86989c730f641ea8567097e121a6d9c2ab034209ca6acc3d507b6401c9b88c18890b0f5463688cd0792330c51a80230032004c00f8485097e293c326808f274a48ea242c3c909b2330c3c285b50b4e36cc24286630c9a3d126aac3d707b649421e4ccc30aca0f246ac8d55146a0f544588fb31f0e342492f80a30c7e382e25f84889ab314b46ac88b11bc73ecc7c38d0908da497a6acccc30aca0f226aaccc30aca382c29683d5116230dc71b452d9c72330c51a856507aa14b463688b10792378a296c52d1c7212fc51a4c198ace4f92524c3d707aa187c2b6c093089114b6296878507aa15b46ac8d551f5914b666185650eea15bc60c858d115e22c47d98f8726de3e6429684df109216d42d783d707aa3cb478b84991e521edc343452d87b20f542b78cc30aca14d460c858d11623e1c92f863f1f663424051848d18da14b45244e3999860f5478f4e3798da2922296c3990aca1d7c8dd864d0a5a446270fc6c32ae1382e2c68577127937c6a7288fe9bcf22c41e44c19998628d41eb83d51832378e1cc856500460064009801f097e45d45274cc3998628d26d9ca63090a294a6ccc3ab078535d6049862299b30e647d98f87268a3422661c4a918cd31b67d98f8724ce4dba633c3d507ae30660478444946b28f42b28a35183216342bb893a98330e641ea88af11623ecc7c3936f1f32041c35b84fd146e30dc8958f1f183228fa51aca3d0aca3334254839907aa3ecc7c38d0924be028c9a2863f091228d261ecfd524bd30de7d98f8726de138c7cc4c19a8ae26f41a98f7f127628f44ff8f6b01e24b0a5d8c0a325f512161ec83d507b6159c27b8485090e1adc31f8d9897173b6c2858e40970f009c310442b8856550a5b6c6f121e52d7e1cb864f0aae1e2a5a7c60f0c162aba522ca45172e183c6674a458c1a182c5c44a438732495a42dc053216520be6ba877d101f1dfc3e5468983ea1a220e5c17f0395073e0bf86a5060a167c41781ce87c710741f147a983da01d2290d1e318ae30941978c8c82fb14840be475f8976193447546d38eb23b52189c37906251a3e1d585572ad9172e33d90428b330ea42c9c57720a9145e067939c8a2b0e5c32788ea89df1dfc94c44418aee155ca77443f8aee23aa165c3b91b6509fe437888b11a1088e19993cc807b14d48a240278eba009c2cc82cb042e3a9a019c43f1e7d009e3a2875d0eb255f42cc802703da10642f88f2d1eba00f421f8ddb1e7e00bc28b8e4d05f63b7413f926b1cf1009e2cc875d0066009c753821b204619ca013c75d0066009c3398599007b08a476e40278eba35c43ae875904463d7401384190a2e39342cc81ed2afa00e42f887451cf2061423e8fbd09b200f41698e37081e0f543908515088216f201ec2fb0682216401e868f0b25009eabe875d0832145c72682fb0b3207b401c874505a2172c01383f909b20d0401ec85b10b22364347803c8883116c2774027804e09fa111c75d1ae900ce22085990eba1d7c1148de70ebe1664114875d0da63a3c3af8599044608a43ae87a9006639923d4c75f0b3208a43ae87592afa07b43d48eed0e8a09fc17d936c8f5316641118229211d0c9619290f48ebf1d7c3ae84411be216643698ea70eba1d647ae85992afa014401481ed00ea00a40f687f1114243d473c82211db91d7e3ae80f51b5d1b4e10b8edc8ce7376c79f84231e9517b69aa81f503de364a0e6c1cd1e7d173616782d11c71166601c85f1246d10fe6ed841f1e590736796841b1e9505f62f6907a807b1b4c2cc81cc80731d7401e85d30eba3cb43ae8ddb0eba1d7c30c80391e1205f430d85d50eb200bc20f87451cf23d7413f82f92afd0b2e3ae8edc82fb17543ae8e790ebe1d7478481fb1bb600f60778edc8073186c2e785d50c321d7401c817d191e2ddc68b93b1277650c46128c87177a3214088818f015a194470f803d1bc505f601c861b0b9e18643ae817d17164eeca188b4f087e2e1a0bec75d0eb21d7c30c85d50b9e00e430d817d066e3c220bec5cd1a2e3c245c5833102fa1c0439787290595173661e93bb28622ec461a843f8ca23d62165cd1705e6332c66c8107265215ec1c58cc5233a157c407890682fb31b468b8c188073186c2e985cf0baa18642df875f0eb217c43ae906d1d020b2c0be8b5f00720cc460c417d85961d742f887590ebe18642ea85cf0ba6186c8368e81071a16fc38085cd066e10fc77a8f151e2239bc1d583cd0d821934320817d231e428443388751eee)) (q (ReplayFast.packedGroup 6 0x3ecc467816702c6428c2a8855f0146294c531848d090e38e431f84a9271e28f2524ca4914360e2c1e483d507b625441d483c510d23ecc0b385630abe294c8038a629493286c2138a8f07160f2452486e5073a047c531855f02ce20347d9886914962a5c99192a694973ddc9f14a498046004c1ea83db02461b8ca5c4a3582ea41c49fd49f381de03d422249cf9f3a48aa4dcd1590ead26ae2b5924c933b1b944cac39d05e125e615c83bb272525be35b949e92570ac4197870f22d920b61ec83d50cc202ec7f643c9805e20b41e48a8e905b00bc51e81070efa20ac5318111139e20b41ce8a8914921b941a982f1057200bc51e83d707aa286c4bc808f088a03d47584919871a4602416c745105a25444e7802f147a0f5c1ea8a1b07160ea404784450892057425484bf043e180c0928a530b0205d440d881f1efe3ecc467886721463da4111899513563e8c4f9482d939e00bc51e85af0b4e0f5c1ea834f011e188c224482b87aa0f6c3c8c56909f11c4e1a881a105e51a9685188910b1d1a261d595188d0f0cdc1e3456d87764d42296c1251ed5108637591c282d7286c2138a2b0ad6280c25d8569141600bc4ff853507ae0f541ed84211446114429685731426413c28c88af116222cc3808f771f661f947e38a330e762784343816b2ade1d3c4b786030ad905ae2a884db10920d7c6b9816b0f2a359a343c427145615a450584211446286c2b58a03097614d42b9904f115e3ddc1ed83d70a5a284c28c87011f8e28cc458888708a215442d785a707aa11bc2388f2d0c7e194405187910f62262c7958f290d921a444dc8f251b66188a296c427145615ac5018a1b097611442b48a0b0aa20f542b884c50a5a413c3ca8791115e22c47d9884906be359c6b78d5702d711b4271816a8843286c2138a2b0ad6280c25d8569141615442108a130ae213142c388b10a5a1f1c51985c388a2484a296c5511436109c515856b140612ec2b88587115e15a450584c51ae6114442444219436109c515856b140612ec2a8853507ae0f6c61b85190a5a28cc38089e10aea0ec468e43cb9f0e497a10fc0f51a8d08565c58ec881e7109c515402f805e0f540798215043e0f2c1148420843f03c4017421587ae00bc079821f1d3e0854764421f87ae00bc10f815b1df1087e1eb821f1ce603cc0178ec904523cd40a881571c9238c482b882b0b8518b61dd882c843f0f5c079802f043e3b22079c02f07ae03cc0778ec881e700bc1ea862d079603cc76c841d1d8118b620c85a70b5e1892210cecf08363b021e5c3cb1e3e10747a143cb8842106c792402f883216bc2d383d707aa0f2c9ca802f0c4911fe760841f1d9100be2d383d507ae0f2c9ca85af08321884017862d07960f5c1ea8ef9083e3bc2017c47f079600bc20f83d51d8111fe07a899c805f169c1ea83d707964e542d784190c42009c1ea83d707964e542d78419005e30f479d402f87ae3cf41e583d51e2e00bc2d79395083207b4764821724d63a7c739847f0d1118b63b380328b9316142a744e18dc613821e5c4190b5e0f5c1ea83cb2a5230f46e843cb87ae370c1ff83ca89c30f541ed94b8879724ac1ea83d7083216bc2d395291b86375c6e885c90c42292c2708a7514b6136c343857308021e9453a855312321d144ce84a907aa0f5ca948dd11a1e0f2c0198027209e1f1c6ec88af1162284c53e86a50e2621247c3838d0c5a1e2a343ca810b6a16bc3438a3489c3292c2d783d7133a12a46eb8dc31a1e24ac2da83db170e14642b785850d0e37549eb84e10cf229b2270c4db09c21264864904e970f0f541eb95291ba210642d385af170d292e2d385af08320f541eb95291ba218842da83db183213dc29a85690cc6374c52580270a3130f687c80329497292c3268a7c986f16146aa4a358cf237524cec3d707aa26746dd8dc30836371a4cec3d707aa26741eb83d51e3e107c79849ad8aee0ebc940452d87ae0f6caab447f905643d2213c9ad079211fc213841b085214b41eb8dc31e6a08a4764447f935a14b423f83c907ae3cc420f841d1b8e3d0c1148ece935b0f5423f8f1f07ae0f5478b852d0792108421183d51b763c941148ec08a5b11fc1e483d707aa14b406d89ad1e3e3c5c2498e0c935b10642d383d7135a106c2138e111e6a3e9424b8f38935b10642d383d71e62384c20e8f431f4a127c7a3452d88fe0f242968dc707ae24ac20d8dc292570f546dd452d88fe0f241eb83d5125614b4458858f133b10a42118f168a5b0e641ea8fb31f0e14b4684925f014618fc244893d140625fe2bb827f2a1924ae23f839907aa254450d950d10d23ecc7c38d0924be18fc29680a30912294a296c3d519b2378c78f447f87320f5423f852d14c6254450d83a918da4b9a489cc3d26dd24461a295228a5b0f2420c84c10a5a24444588f8724be18fc23f80eb01e20f241ec83d5091a159c29a84190b5e169c1eb83d507b63c5ca948f2507fe1884013851914b52446254858e8a5b11fc25483990aca14b46ac89430b32282a296c3d50b1e22c46f18e36890b06040c1836888ff12a423f858f11623ecc9b78f871f32137c08588af28ae15943ba85731092114422c848501ea12a42c788b11f0e497c31f8fb31a124dbc018856516be028c1e580af0fee2444870892b122614b44dc49118796247c488898b0a5b) (q (ReplayFast.packedGroup 6 0x17bc47c406780ce1042740c6330bf216f2026c04d205539e62448fef1ce939ce39490369ccb0e34a864e4b8aa6162a720c907121a3ecc4108e409c9323d447f8f7f0fd239060bb88dfa6de237c6844e39898a15c428742cb827604fc017401380260b2a71bc0132a3538c600992fc9c23004c94e4def802653426f6c01327cd37a6009948a9b77004c8674c67802649e258dc013280d13be00984ee94f3004c8534a6380264ad2529c013265d292e0099276948f004c948409d8026027223cc01308f12796009923c861b004c18649a380264572396c0130e59258e009900892af004c90549498026463249dc01320f924c600990749247004c82c491f8026411a2dec0130b79009600980248d57161439387bc8b5f431419081e28b4f21c419593cc89c3173c332446996422b9ca2b8b1a88cf17d410d93488887526c434442796b62d741998b6487b3351c7d143d586f20dbc176435b808e104c87090d284bb063c12e402f802602cca8840238026176c91e401f8d5651ca00cc019003e37b42338de8803f11ac2368f1e80333d146f784691e4d004e1ea83d90046007c1ad8443005e22c445a8fb3119e13841ac8a530ab205a40518013123e15ac24684870c7e12a425f86a10c162792009c443003e156401784e106b222c47d981690146258c5298023074a24c41d3892307461dfc21385af0b4e0064009824528da0e7c153829b04de351c87f402f805e110c4a48d29003d13862218023003e00bc4a4847b8ae20f5a221c01f0aee008c1edc3a907af1564511435b805e007c4b184e114f20d6c437888b1a510d6e011801f12c6138452d895686170ccca9b402f92c6161423d801f09c2008c1eb83db005e146428d8701024a268c5238957127624c422183a5066612a42c788af1176214c438830b06b60f0a523c01f004628fe1d48f829467041c7b64a238716414a509d1331ef2416a501c34521c9278619e83c69347156400f49639346219c01185b512c5268e0118a4b12c5262e1c3918e92c7008c00f85590716262c0478963003e008c1eb83d5088a12a42cc498b948e008c4b1801f127312c44ae4743820e56122dac3ab28c105ae4388a7c81e71c1c8ce40238046006400f8dbb14661384501816b0b0a284c49c80f313c21d0c0a4821f8262392a079ca63003e36ec51984e102d6161450989390a861dfc04784270b5e169c1eb801900260f541dd80f3100a1f3c69488af1efe416c4d1821f054e09147ed839f28da4354311826f01d6111a10fca63003e36ec519816b0b0a284c69488b11f6615642da40f39b7628cc0b5893914c6007c25a858f115e3dfc82d89a311623ecc1dd85430efe109c0798559043e16d64c58a3f2aa612fc05185b4843f0a9c1228fdb073e0c520b5ca231b7628cc3bf816b043e3eb2511cc6714c5280e531808f1406180c91d4a038e02288c5018a12944736ec51983d707b6161428c4a03803e36ec51989390aee1384511870f13c2298c00f8dbb146612d4270808f084e16bc2d383d707aa111422484bf0c46280c2aa8587116a233c34f86a10cfa194470889a29b7724e43d28e31115e3ddc6dd91c09c6324e42c188d1003d385e433922a9c2351b44c54e0f8e0244f2515c557145538363e688ac9bd71f342404d2b8ab234ac8288d989bc70914153829e9baf0e3437c4dd1897a370e89d91409b7f0a9c8704dbd896a16326ccc38b1b3136ee33c8a329b2716148a24d758ab23f426afc5752281172e1da85ca9ab344ec8904d55820e059a68ecd7d03e207fc75548f1840207f46c941f391e207cc0f79362927b51947f945b587b20f5424385b50911247e49e90a3123d07ce74281f31d653366445904e99873c8c799841f1b9d31b61d89042987b3f2c8e04c1981be351a520c3a9274528fe4c590a3140516d62da85a71832199a51bc0a301ed27feab4858e937b041c0518164884f109c254801f005e26f425f89ff13cb257449d49bd884e130421380f12476180c00f8559095219b47b79147116920ae1ca8d5e884f007c9bc84e1088600bc4ff9379003e12d42708c37117621c44588fb30b5e169c310801f09c200bc51f842707163db45208223020e27944158a3727f63d2c4de87b1068a3d2261bc5591edd110e1eb83d5088530662b586648887110c2224b87824a26b2221c5af0b4e0f5c1ea8d750885296e1d4946094730e348dd4a2b871a414a505c32b070e52448bd49f3869647924aec559170d250e90093fa89c325742708559186e27cc52d8a0b071615c42c588bb10e20f141d4894293e725742ac8a2b005e30dc1ea89f3147227fc2b8858b1e5a22c47d993fb1eda26f427186e51eb927ce5158edd07ae0f544f9495d884e2572515c4270f8e257651584270716156437c895c97170ea4aa24b878716166254bc7c7090125e61a68978951f222445a4a89aa0622c2540c3a7078911ee2c283d707b611ea53ec333078d11ee0a1847a94eb19b42524a6d83e239d2531c02f13fd294e213895c949f12bc2289112949320bc86a4a3d8abe1b247d54a1ba7f625468ad84e8905b033c8d94473895e11ca2dcc63f09190f2619c83c6803f29245448a1b084e2a3c1c583c90b6a16bc2d380230032004c2dc801f12a221a451e8fb3254a059c4168563149d25461e283a912a128f650d838b07920f641ea886910da) (ReplayFast.packedGroup 6 0x132c7c7872f124e14d4296851c824715641c589b1074a0f142c4886910de3ecc7c3888b1a12048c0e0cd291389048e2ac94210ace26fc493846b29e500864e5801109b2274c01082432165008648a817b25b2087c47a8f7f124e0ea42bb81771ed6015407c8e488023070483d80111396274c4e0821f11fe222c7258577124d00460e080210022048c12a90d51515095683d85a90b761bf4532825514d223bc49f4255822238d20e0c5a90b761bf41c5818721ba070453489d327f63ecc43488b11a5229ec4ac83c306520cac28089f6838307044938243871625fa101c57704fe0f120e0c0210022048c0c294570382090c4f3834d04063a0c2e682d31c41090ea2b893f07521dd42ac838b030e061419593cd05622514521954b10ce21a40938fb31f0e3db47cf810d0486395a0e0d457030e070410193f1065622c44f385011a52295a101d4570716080c12a922b127d0956a2b87750716219c4348fb31f0e3db4684821f24be043408482cd04873dfc48b817b127e0ea42bb894502ee217c02d827d012a09549ff4203830e06147288e251d350706a2b89170eea15641c5818702f60614194876706aa0d344b889e7074a4f341588a432722552c433886910da217c2e286c11f663e1c4198255012e18bc7b68f9f006204240e0921b243e080c729804f0bc646820e0c1bf0382090a86eca8b13964356a2b8a5e92b30ea44ac4a6595322744a2b8a64a1a70614507c56507160f14507922ca19f0e2c964508fa5ba296a80fc3a922ed23de11c867d11ee22927aed4f511493c5e3068e049a8b0d0c7ae4a0f8d6e21a478b82f293eb4ff40ba49cf8e0238124cbc32b130b0e349348788928b15dc96f48ef8aae0e3419c89cf10e51d6e2ab821f0def3fc46c643f7a59205d2180d08f1309087e2ab933c807b41b401e9071132e0d2450f8389065227d41d2815b21a500f601e906d0b5216ec3a2821f069e1bda10fd06d06920fdc180803d20da16c43ad821e8e8304c49bd421f8716008400b814913060ca40c3818502b608bc301821f125a251438788ee843f1bec538821f13dd1bee1c590d4843f1c3c10f43f78e8a00f41fb906c8877498c9e391c087ef16c42d48187002e16ec0c28349069e054c0ac86fb0ad2132c27c901f0b6216ec8a287410a3d0c063a2803d20da16c42d48187002e16ec0c2893506920d3c0a9815902b627744da86fb045e24ac2b48a0f099613e4180843b0b0a0fda21dc9dd0e8a16c42dd936b145d0c063a285b10b5218842d881870b76061421d87cd1a8a147a01ec03d20e241b41948349069e054c0ac815b219e260c18090d392a64354542430193060c044c190cf21ba249c4e589b10aee0f0c96f886f0262222c8698e4b138143764c190dd125a27bc2ac83c310d221bc7d9888b27f6363486989e6a1bb0ac486e894d27d2156449f83c30ad213ec43784cb111636344a250dd856224ac9f490d314be43562bb85590786552c433886f01463dfc44581770b1a030425480f6a1a715a427d84cb14e215dc2ac8a5587862666437888b0b15260e1d483a512590c0686783c310d23e1c18089831f722662180c3c310de222c4348fb306022a2c4e985591b1a356c9fd8a7b14aa4cfc53443018eea0f0c4348f871f66061c0c28a431a123ee412a825713620da472783011c75281e2ab858a807b41c48368a1f007a24d21fbd01f228900f61948187002206141a4808d069e054c0ac89dd045e26d4158892b27d2283c50384cb09fa42bc27d83f70079433e1c38389130543162ba87ac8e8316143a04e4590ce4e8a702ce05078523be3aa88ef10e2088c915892c9c0b45643aa42fd829a0bee70282fb05fa38fa17dc30505f63a12702ceb905f639126ffc3970c9e12f44754df59bfe38141828df4a167254c3628926a1634dcc17750a78f5a1a4c2c64e83a5b23c5474181070b99423e32789f69b17423c6c5507ba0f62a644e986c914d141ee83d89c10d862742332c5b70b52061c0c286651ca936ae7308e8b03e236aa850c75d063d423e0fa8e4ea0fb39646cf81f11d0941ee36286cd14c940de2db85b10f8240dc3de50758b6216a40c3818503e63964742862503e2023c6cf507186aa41b60469504a0b30cac1e350578656496c914495f87520eac4af504b85623f72823c34b0c3e1dba81bc3bd0d1540ae438922aa04704949ee5009865a0cdc4ee450182861402803c6e31f1d3fce2c294849f9715f496e4fad8f9a3fe274ace95078d201652588049f570caca4a4fa7895e44fa045c08b034608aa7cdc6f121b93de62f990b09ebb07448174f4982be05840128c192429279614f89e505313d1641783d89e7b04c4197870f075e3e6a79dc4211f7a4ca279cc20f26913cde15c834505e13cd63ba855d0fb53cb61ff84a69e570934aaf48518ba22142794c5711c953c9e39b87310b7916261c6929e89d313142c490b709d1008e12280229e3709146f182a700470a647df802304dd3c667d98f8728413c5e083957a951f2a3c2374e8d8b0a1ef271ecfb31f0e4dbc7d3878892a325440b34a1b8abe044450d426584ca09b41c142fb85fe0bec74642fd9c8a0bf471e4f13895e2322784c79f0a6a14f43e08fc108f13be6209950f09113bd601794089db70bcc20993d89dab0e7ca4993bb1ff219642de491f8bee3fe4319891e9d3f))))) (q (q (q (ReplayFast.packedGroup 6 0x62c1de8a7905460e743d8832706ad3ebe154838b12420f14437888b134e24841e288671efe3c6c7c5c3c510de222c61b4f1ba0b62532549c5590abe297a4d3cc37134d28be25a85571f15257e5178a17145e257c2ac8fd1126928be996895f945e2a4c25a85590ae60e2c4af90549df70ddc2a187c29caf0cdc6ad4e418f8e287a3a1c74305e536663268a42937f26fc4a6429385260ab22f6c5ed1d3a39bc0f88db89afb061c0c280ef1a3933f62d881ed0b5206140c38d1d0c4633f42f6957c92430e9c1d489209ac315842c44d1d9a3a35f472b81f91cf933ee3bf83bb1f812e7e2ab900520cd2e461cd8d8e96cb3dfc7bb93dd22fa35325b0c187030a41f2555c1a522c12926209804309f9177e2b587a2835b06b4718406180c200ec2ef8a4894eb03e402a87d093eb0afc8e6485b883e216a4b3c1fb19f501b60368fae92cb01b485f485d8e460b041904773818229d23adc76d004e1dca1c2c39729ea1e2a1a0c3b9054e4854122829903b63c6c86b8b911a8e0e0c1c28de31e8a19b486a8d1b04a21d6c1a08aa517062d745c0856510ba2dfc2c084b51ede515c3af88eb11622dec5bc863f1f66496c58d8b6090bb2e147fb8b83170a493c5be83b70b0615944b68969024a04bc09483210e021ebc483890d1f6620844458d0926de498c04a80310fa21fdc0578d6116fd0d063ad83b9054e48541228de30cda435468d8aab07520d045ce885d173e0ea45cc855922cd21761dc82a7242a091414c81db1e36435468d872917320c842c085591ede0494805434187720a9c90a82450532076c78d90d71a8e0e0c1c28f451a360d042b2885d024a0c843948b65172e3dbc45888bb27e240aa42ec85d07522d8c2c089f525bd21761d492ef1ed50d0615383b9242a091414c8de31e8a076c78d866d1a3639041d482f91fee4704981890d28a62034433882112ca259c684936f1b32498c04a80f900620d0402a885c9c830a9c1228d1b04862e6a555c75b07720a9c90a82450532076c78d90d71722351c1c183851e8a346c55782a7048a346c55083b9242a4354558829903b63c6c6f1866d1c822acc1d594530f5a493c2bd8aaa9c830a9c1228d1b15420ee490a90d51562515c55485651bc62c6c5568f6f096a15cc47588b10ebe18fc7d9925b154e2d869b793f50ace4c04a3d475b87720a9c90a82451e8a435468d90ef0eb62ac455085651f7223fc4458f6f15591d6e1dc82a7242a091414c81db1e36435c6a38383070a378c7a2866d21aa346c1d4875b16c243d45b4896512ce160c3d68ff726061594486880d11ea059c4108d0d01f2498c02a8e4096c32d9c5cf93d3288d1d6e1d483b9054e4854122829903b63c6c86b8d4707060e146f18f4503ba435468d875b16ce0ce42c0922b25be219c43781251efe222c19081770e761ec420b8efb0926163c5cc475b87521d1487a896512ce15943e78b6320424bbc7b58f6f096a53c45b0805511621d6c0948fb30d86237a87ac3a9280143be1dc82a7242a09147a290d51a362e0c5ae85651f7223fc4458f6f16fd2e461dc82a7242a091414c81db1e36435c4a4815f07060e1405d80a31e8a435468d8b91156243745534b91a1de43d45c88b670ac605a440683a9077227141448339173e2e7409d9392a1eb43bc97d864d04862e3a877cb8316f2437632692faa1af0ee415387810efe378c3c1824505323f5c4984f1b87720db415f82c112923c6a86ac3b9048a0a640ed877d073e43544a4815f281d43561cf877d077209146a390331e3542ce2c287270f8e0ef43e0507b867229520aac51f02aa112282bc353133940262c290089d070e1c7414e53870e394a132c82f04c91d061d7874081e715d40794a3d822228f2189c373062540260a194789c4318747105007905e43ba7d7c82f21ad3e7e2b4900696db0e745b64f8f8ad65572369c5d10da50dfe1ba837e8cb7196c9374f85866647d2786c38f29313a8e1cc9420838b05fc0e24e9b86e64a3a4d1c3b913451abe0c586ae9bd337a42404e838656486a729c3a51f5d39461c88f9e9c930ef49df4e3583da3c32133c26904cd38962e794fa914f0e1c4534a53868e294a710c34f256138562e7934c9c030d4ca5a4dfb869a5142531c34f26210dfe1bf8a629b031ec48484d378b0a40f47958f2694f7161479387c094e31f1c67f4a6d8512219a534d2bd115d299615f813b1da5295e1cf8661227127de3be948e93cf0ef41c149d38716415a4e5c2b11a6d27162b1954a8e3716c42d4871a93830e2ca9c49bf93de45ec5384975871656124b8c7a10f461d843e6495982b213e24a2c5771f0924fe7d988b11ac9246e80489b5066226c248bc3fd086518be3058e048bc7061c0c2862e8527037c15382ab0b6e16c414980ef01ea178a317cd811c0207c46fd45e3830e06142f1862f1242246c4a6867d096a3a8c5368dca922b155c2c4462f8c5e090c4d3462f87460d7682d80cf1efe219c1e2835d2715178e4d08935142e033c33e84b51c29173648d824312e914061a6940a84ff0e2c2b1816684fb19ec7fb42558976257210fd3b9238107061cc817b86620f0a091c34d0a01008600884d91396274c0108123038222bc4588f7f1f663e1c7b6821f020e1adc12a89c50ae224540bd8927075205dc7b580550252237a0e0c123030e0d3428081c084ab) (ReplayFast.packedGroup 6 0xef409283a9054229cc09889f10e5225e44f989cd131625da67dc67d0766471a275c3cd07a604442754c67897e487244fd05b1351144e098917b113e144a2dbc7b10b6d2d861f384bf2aea121a58dc81b22f50e16327838495331b144c24a938a6a1f02525ca4b0f59139e1e683d30aa6139a3ebc32906660ce44f887d713992a161e983d10aee2a148654a8b86660ce44f58b6d138d2a161af86f894f70f4c1e885772195296e53587498ae20f341e985531c96296c52f88b10e92542a52fc3d307a2162c52f88af06be212252fc3d307a229541b290ca94b70f4c1e794e31fea3ca205fc1bf017d26d61d989b494a74704525c49724c5289e9af8620943f0f341e7860b096610ba50dc187004a0fc427c49b5819e26d24f7c38d095e27ba50bc6791f2527be33e88c893bb3ee419c94f493af0f9c96993af020e1e3c9f78162844b089c112844c93a31b2450d49bf85720d1489b492387ce248c35b92972aea18fc5d8905e936b0f3c1e88581202e05da000c2a7000126c60489462934f0e3491549a38c9a16224d0c73b0a3d266e7d9886914b514ce2b283d307a21dd42c0853310e239924cac1071323023c0ae49898c9a497a451c64d1199208e1e983cf0262143c451882322f5260e38783af026234924b5c39d0dca4c8a4b1c3bd06da0dbc19387b10545257e2b98a5492af1adc3ab49539e1e377c0fa8eaa929b33ac67b945718a1252615c8994926b0ee48ee492d89e6058a493c39911d5248e2b392d91f32041c47f93531f892486a3f8c4d19ce1b34679491f854a346a36cc61503423dd470a8d1304921b6401a491b8aea15dc59b48c1874e4152439c3892a71203e6d781f51d1d20161b98fc28f6b21bc44588671eee0eac2ba8557214e24523b2c3bd054e3f6a3a1cd6d1abd1cb60708ed68e37155c7b7435d87520d72332c64d1ac118d625d8f888c4f175c31a80348003000486a45ed800229ea2f1c0011a6d173600088048597000416545bd80023a022ddc0011e4d16de000891e8b63000476a45a980023bd2017c001005d004e000801289c3000471b4479800237ba21ec0011bd90c660008de8860300046dd42fd8002319a168c00116350a4e0008a5284fb0004525422f800211e20c5c00113450626000872c830f00044b141858002255a071c001129101e600088c0807b00044914035800216f2012c0010049004618c879e800300d40008011030e062c0c2803d03e601e4071836b045e0cf40c4839d04fa0c7c3ae8a9912a60ea4869427d830a00f40008011030e07cc2db80e3045e06241ce839b09c209f40478e5500f20cc4180427d807a00440c38001030a07cc0f685b10b521892117c011000200f40f690748313038c1b580790022061c0008185007a07cc01a818b067a0cdc48d90a113a1038e01a80790022061c0008185007a07cc0f685b10b52062c311862520ea1d743b0808f066e0cc4177843d1a0626c47e083b919f60c8c493899b13ae049413e407981c600440c38001030a00f40f9803503da16c42d489b500f21d840c4808f0c4906260008011030e06145b08dab05a2362a071c0e30022061c0008185007a07cc01a81ed0b6216a40c5910305dd038e00881870002061401e81f303da16c42d4862306d60044071839d144e0e6c4c481870002061401e81f3006a062c3ae8761063e0bcc4ee81890c9e19920c4c011030e00f417e40e386d600440c38001030a00f40f9803503da16a40c4818b136a01e43ae831f123627745b0808f1f4a0a6c74281bf134101e600881870002061401e81f303da16c42d48627143e023c19d8b60807b00d400081ed030a061c008815b0e363972000c001006b004476e40018022038c01e8001073e1f3c008907101c5000600880e3007a06240c58d4700023f044fb880e800300440c2818901c600f4137952b0b6216a40c383a30b76054c0ac815b06aa0d2411786210f9a3d6c3e784190f6a1e3c06c800105262772000c011030e06146fa85cd000201e47748e63006a36b2000c011030e06147278d951d16000441384d480f300440c283051c7636147218035806a01e22e6c011030e388c71683051c3516ee071801120d910fe2ab857309624014439429386920ca4008892d13de023437d40e38b9a25aa06bc3a90b11005e989902c8023004449a80e3002d00763278a2e802f00442db85b1002e007434589a101ae033c28b867d13120aac07785e312d5038e008895f05520a9c1de896b13120a4c21f8a17072a061c0c48185096a15647b788b1116a3ecc46781690d421a7c12b866d1cea038c151443f8c0618347208d7c8527262451383970c9e285c25a843e8043037c1514011852606140088faf0b9a16ec9948021066e0f1c433886f1efe222c61b894d15163c6c1d4856522ee269c153899080230a4c0c28011152617b44a68a5f15160ea49168a0f0d860d4c54245ed92be0a4c5498011071617b4154892124860f122f6c38b01de061c0c285cd0b760d4c2b68d890bda260c3b087428b7716c42d486230f9e35f2149c95f030e06140778faf0b9a0a4c3e38d1d0bda33f4301876506520d3481b83c70a6a1614433886d0f363dfc467863f137e12d4350429381be03bc2d885a9030e06240c581850b9a188c68e8d111b12054c2dd82ad052627da2ddc77f0b6216a40c381890b76)) (q (ReplayFast.packedGroup 6 0x299a368c0930ab216741e6800700060f4c2ca81130da21392308c5b50a2729fc53b850d8f8e35ca0f8c0930aee15641e683d303e229ec2c5835f116222ec7d9889710e2059c08386110a2614345088a5914be088c272832913d61adc4a445138126156453d835f0aee162c4588fb302ce041c1b28f83024a22ec4388897115e22741e983cf1046538c3808513141227a452f944507760ca483989c28a27024c2ac83cd07a61d2428984e513be26dc35b874b873a3cda308c0930b6a28c452d8a7e83e3024c2bb855903e228445458a5e83e3024c2bb8559104629ec1b2835f03e2414c4ef41f1812615dc2ac8a7b06ca0d7c6c688bb10e222c47d98167020e0f3c1e988af113a538c7c18125116a22145b689c7288a2db404983cd079e1d2c1a4896d139a07c44fe8611097a10ba0f8c3cd079e023c69d8d5d1aae343c0f881f908724fd469649cd879e400c6ae474b8e02024c191899113fa12f41e683cf13fa1054217874b1a9d271e1af83650126156482989b68b6b024c1e983d1242621a42da80930aea15641e983d1242622c42c6881b120e294c49b49a98d6e43ca4c9c569007a1e6a4a7c1071d85239e1868322912b12d404945338582492a286ca59138e139e04993fb0222204444c84e689d71cac390803485c7041c7cf40939432024c9968a94812728640498a610abe0b8c5398533151a0f341e9838b129e0ea42758a870e8227c41dd8513139a0e7415c83450a1a203444a81671107139408386b71e6d14362be83d3079e3dfc44e8175221a1432289c3d313a113ae4a783a905c629cc2be809314c214cc54687c709d627c44b589cd27f620347d98f7f10d205d482d89f3135113ae2758533151a1f1c1718a73129e024c53094e1139a1b941a9876c89d70b8c539894f0afa0f4c1e787010e52144c4f840938a662a340498a87143229c41cf899306d61f1c371836d208a15a492689cd27620b8c539894f0752282c4f88729211a145c4d4888d05fa2944a5683291ab5024e4a78533151a286427582e314e60ea4049847513e1024e2998a8d01262db44e640938a662a342b480930d6e28642758391110604941dd83a905c629cc2be83c310ce21a44368f7f1f6620cc82d81771352030400089932146294444688e712c61e8c7c7865704fa26d67b3832712ef0b0417e48e7837a07444bb889f8c1a226e0c78204911b15a43cf879b06da197432b827d0b9a417417e488385c629cc1d492e0812728642998a8d09d6024c4f883a505c629cc23a894e90cb0aa491340938a662a3427582e314e615e40498f7f129e0ea482d817713520304000899307520e2c9158d5b10da21ac52888850fca287c3ab8a3b0c0620fe04783e70faf12fc22640938a662a3427587d707160f34433888311ce41ac50f8757135228ec301860d12ee0d240e880931de208c411982a51fdd1f5e2998b6d151913ae19c8333139a2db44f8447587164b8a171c533151a161417184750f8e2a1c50c87d7071613ac81e883e89d714cc54688650d6e223437686ef09d52236432888d0a662a3423a8a1907161f1c54387d705fa20fa446c6b70a662a3436d86dd09d729844e6855f09d6226c40b93fa90cb253c432866d0a662a3423a8a1907161f1c54387d705c60ea4915886710d23dfc7d9888d14c2157c9fd954b139a028c68189b51326356c52885df0cba0bf444f49b58a662a344da889e9a07134495549b5854e3efc6a3865f09dd223643688cf0a662a3423a87c7150e15a43d1863f0d3a1a6c3058a3b275e12bc52848658cda14cc546847514321f1c54387d7079e0f441ce839f139a264c4a783a91482356c433886914a23fec7d993fb14c24ebc51d85810966128241fc9a920d6219c7bf905b129d11d617185850f820dac1de89a908ea253c2998a8d0f3e15ac52884af136911d623a8a6105c616143e08a19129e0ef44d4902113e214cc54686b71f5627343728a870fae495223ac2e30b0a1f041bb836b1d1a14cc546877f099615a43cf8ff90a9e1bb436d85bd21550b8e39d89f10e4e2a1c39887370a662a341e683d11a0629842af886521020b8c2dd883f139a0e749bb81850b6e264c3ce856b072a18fc52880ad08ea4334446483f8abe0e4415886c9065e04448bf84ea85c74204530855f13e22a1c17189cd0f770ac419793e885c71a0c4d4863b0c661eec2998a8d0efe0f341e8839d0b6e1e743d0853d14a20e0c25782e313260e54056865108e220fc8d342e385c609dc074938090cb340c530855f0e7627c43938a870a662a3450c838b0fae0e9468885390ad6294453e954b1ab621a405189931f664fec0b389cd020e219412486590c7921961cf87370b76061432f81af10c934462998a8d14321c9c54387d71a06298439d89f10e6e34442dd83a514fa21a47d993fb139a138432e865f1a2534461d28533151a29f44348fb327f627341ce8d110d6e1e8c32c86571a27264c6ad8a509a23157c1e683d32a1621a2681c73b13e214cc546858514320e943938a870fae15a426587310e6e253c68185b721020dc41cf9219132600f42dd8d5b0f3619745284d038e021cec4f88533151a28643938a870fae0e2c91588671efe0e942b4858120b605dc4d480c1077a3e6c8c989cd13263a0c6ad81bd14a20a8c2f1836f1f1d33f632f87a28a67253c2998a1893e7) (q (ReplayFast.packedGroup 6 0xeac45792f11175355e29b90e29aa70914152826e93bf277c4a94d4f8dca2022170c82f05c134ee05091fd08be13aa69bc3ab076a556a696c6130c3200d2692c4d10a39344e265843d09d634461f78eac99ff0d2c1154a9b89a21ad254ac143140502161a782a5034202148f74a7b828229ea546c3870b1a4144a2249f7857e27da545cc9b1926419c613495f874a257a544d20918c52a1e2ab8573150b19f42c395671f7529fe26585671a3129ee09e802494ef15cc256904e94eb0f548a582f294e706847d882730f1e4aca535c5ef0539299e0e8834928e529869d894370cae062252fc39f19fd296e9dd822e8e4b08bcab146bb8712414a164c83b070e0e9c11c82c929351aa63768012898f042c3f0859f0d76131c38286a88b631f1c9dd85b129260bf4392956294b31f1c2d84a53826e0bde17b800894a31c7c17e4a498cfa421a51dc65f0cb200d2518c57511b1192630486490d4128a633e8fa6944322ec2d3c3870b4d287e657951f18b928661dc91ae94230e349f8922a862b0c5435893bc94130e440b445a58b4a424a503c63f260127f61f884fc93f30f7c23849f3866641aa4f8c1c5061127ae3ee886093d33ecc92e48199f72206482d49e38c1a0cec3ab49df840236724adc95b167d27662ae94a2939b1e048194003800629d246fc00311bd073e00181ce80f7000c03d49c7800650ba4e1c0032821071600181c48013000c00447e180061f823e8c0030fa1218600188608b3f000c2cf48bd800622f23eec0030fb91f5600187d49383182c3aa49bb889e122a4dbc39724f519fe1c683a7077e21a43ba864f04723c3478345e98cfe1e9c2f484a0803b0e5c00e499590820a124bdc3930ebd25b67e988b092c3074431680c12599256e59d870915fd25567bb9336928f22947ce8d309283160433e80cf20b640547d3493787ba13f2497c4bd26b524a61a992e491d721a453e48e38736068415c90b091bb12ec6f848d987563dc48a048958966183c7b44823848a51b468d866d01823e9a405d12b1fe2392a400c4b513811fce98983c48f6b21a4732474d835e0bba3a5c0c50b3622c238ac0c1252a1c5238dc0550186166e7d98f870b3511061d984b5019e110238ac8af140d1b463278397096a23aa308c3a91f02416a2dac565203d167645288ff11161c6a2cdc003073215949b78169237603e401890ec89cf06cc88b8a4887a70ae41a1930487a31ed486d43cf951235921e6c0030d8a01547dc92d911fe03e408687e9026e34247cb880683e3182c2598f68826b0fa490140938ace00bc1f88fc4800b203445788f51a124d142c640038006024c2ac83d307a200144a383cd12b61dd40f84005800624dc1c585b512c2024c2ac859d000a0f4c2cd83cf07a215c469490cb14be22bc45888bb06ca0ca444e8fb310e2143ca718f6d024a1c0417f892f026a0eec839880b1252238ca228714879b024c2ac83cd1ede000c49b85b512c2024c45888bb1f6621c47b681071f3e255453e9009125d0f3600189370b6a25840498559079a0f4c4a084e712520e7430887c712aa22542c788b111763ecc44b88711eda139453e81070d6e3cdc49746cf9a0600d2308c0031282139c494839d012618442b98e4a8c23000c49b85b512c2408449783a509ce24a41c580930ab20f341e988b111763ecc44b88711eda13941e18a7d020e1adc194895505e20dcc15041f18ae6432a003c5730ebd000e049855914f61dd40018a29012615645424003800607c4049855914f60d7c2bb858b11623ecc0b381071f3e16d43088a9b117621c41b284cb0ad213ec378800713b1184600181f10126156453d835f0aee162c4588fb302ce041c7cf83651f0604942658569079a0f3c2c28d731aba355c27d909121361e3c3d88d631ace1a446b544318b0a132c2b4877d0f363fe4376836b06e217b490b87c2800f5114518400381261564003800306be29ea003c0930ab20d9453d4003812615642bb858b11623ecc0b38107117621c47c181250d9e07c43a587c70da2000c5048a5f0446511419489e913860eec9c640038d9e024c2bb81250ab2162c4588fb302ce041c3a587c714f60f341e784e70006297c4db8d53069e35746ab896d213618346b14003812615dc2ac858b1162225c1e983cd09ca1adc2738fb302ce041c1948003067a0cd44db894913bd000e04985770ab2162c45883291f66059c083812500061d244b64003812615dc2ac858b1162225c1e983cd09ca1d3419486b709ce3ecc0b38107117621c445a888503e2140c003800500060f3c111813705ee1fcc91a84310c22278c4a489ba8c2322ec43888b11f6622bc7bf86108da3024c2ac86d08e97024c2ac858b1162225c2da83cd07a628c45358a5f09ce139419489d90d6e0e7479b89f9066225ec3a4c08d02b91b3e04985591ae629ea308c09307160ea41e18f6b1eda0ca42cac12513290fce1cf848107e653b42ee879c8a271b943a5450d82ea04944c841f183e2024c2da855914f6144c28684d90126156453d835f0aee162c1b288af113a07c43c285b50b3a0f4c2cd8595079e208ca71871511ba236436786110da3414c51046118dc635ba286c0930ab229ec1af85770b1622c47d98167112e22bc44e81f10f0a16d42ce83d30b360f3c308882329c61c5446e880111b21b449fd8a6b0a1a) (ReplayFast.packedGroup 6 0x428c88d847290c70e4443149bd94e626f453a5215854e3efa909c0a30045346e1548d1aa417158ca96446b8d3611ac7dd520187fa12828f7c39f0cbe17443d14aab873e197c555406780ce47ba8fac78f24e228ea4fbc245077227da8f7c5f920220a724dcc60d13711ff622685f3088908b60d081d9231208b407285f10ffa3ec28f6c60d24e91816302860b0811237e07c88dea3c70a9c1ec51dd8d8a0ce49f64a478b024ce218bc317148d474e1d290cca333155ca5149eb87761f148cc83268807100c20289ea920712d448151cda2662faa8e3c24b004946ce1a392b8a35f428c5de51a787fe315a8d0c34326c944a625d9129079d46761cf919ca32b15a431f878f232a45ca8cec2b925ea46328cac3dd09fd463e154862c835706ac17e51298ca244a2131c26307a93c261cd877f0f8e1b9468b93bb0cb23c2276ac4ad1da9463615c83bb068643a40c2873903b240ba8c0c24b20f145fe565908915c145f61bc836f05e10d9e1c3818f27c20d9c16b42a5854a208a75ec1a11e3626f41794893aa3e1c1c6304009912600221c0c7071d790a4e149838107b145d61d583a9165d205640a8222a2c30e941d48afaa2bb326c2ce8bbea2b73e1c5af43cd9f7223d47bf93dd079a498a218c569244210c28a5c65122954566a9a8f6ea2970e24a6e83632221420e81e9083053910ee7bb8f7f27ba10ec0929308a0f30ee483c51478fa21fba89fc0d3227b0354012490583a2241468d513b86960aa40e880912845439e2ba8d649eeb0dac7e94e63877a16148eb86830bda1f0439886850efa0914153839f1ade28ec55590e69adf0ef415392db1a8e0ef415382451cc643847ba80b7035e35ba89cd367154544963289124a233030417340058732155400251158c9a249a00ec67d0039444e1d681bf29a91e9e2ba913b0f4d444685180ad27314436209910f09f1440e1cb880a90f321e4430493f8ae624fa2fdc5731aca19f44578ffb05cd14667fd8f7f08a212841fe85190a3e130c092884906ca05d20f3c5fb03cd175e0d080e31b66175c78d50ff8c9a1944564504981c628ec13a8273049224ec0d8803483d707ac28c502ba1462b2a5b0c577079d299e0c292aa91e715cc6b24045808a23ca23ac3af08e91b662b38b6089d30d4436c41cf8ae213a202dc05b039d0b9e256902a85c30b9c1704a5b8f8e296a4fec3b914cd083e1cd9194823b04744fe4061841e018272ac3a91ca914ce3918532923f091448f48518eb22142036d04900d935161dc8d449f0b0e947c24f1987323c62784c7c71e1113a62a984e8a1f30ea496f41cf8bd6073a0e0c3a503813d261bb8f48998312f466050f5897a32fa877c3a707522b52876c3a707522b7286ac3a707560ea45704815902a4482869c0a1004943362ac838b14a942fe25684b1190942c61ce81850f3d429e8518bcaa1431934a5149158c9a2452230c24704921182401c8030011426e3e386aa9dab0ecc76a5099aaca0f12849c39b13d142261d393a282d705ac45d4ff1873a1bbc3ce4d0d8c160f7c21a4a779a1a3fc453b508181c63ec26acc5751ab11ba63ec86e9006927a67c389e8a0fb4f14314507587321d7a407c80f1d7541c62809342a0db18343a749e9a29e27a2755c5551d55419625e85caa03f407c345500ba8e61ff48054d519f7a354413850618bea28ea81bc56707de13e27edcfdb0c4540ce4788ddea05715cc89f501f84924afa291c5850f62148a690cd2116451cf60ee873c9a4334848ab50178f2a196488a49a18c024d0c0a189a08b931dfc2e4500b947609d23c8c4cb0f213fd62e793c29fb7102c2f8851e820b0de4082893a9f8b161499d4fc3889611142e9906e9d5b4c04756473d8e7a0c8a7e0c3d51f613ebe12380a091e723cc27a87a29f370de412483210e6a00d20f5c1eb0a3529d60d08a749f2f40447cb49f5881a01ba331c2751dea198a0a2c14513e93e5e6ce8f718be608ca6cec2331b3a08aa7adc2331e5308ac2ea90649e4f13ac3b649df9b4e3ac40fa8e868baf175c793495392a6277c6dc81f91d39151e2a485469e4f44441394f1b83424acc7d84155881605543b84ef584ea176c13746ad8d5a50122a3c54728ea0e0a778d0010eba17d4a63851e9dd34e249fd49438ab2250a3f5c7eb11753b560678d7c9d5712ec2e548c987322322746c74f05fe1d5a534ca691edd3a2e2b48f9a9d0b0fa48304e81947655aa731c5850cb2197c27785bb2079397629b91ec8bfb17f42f8844a9c831ec4720406b8996146403590909cab0eac1d28b068a5714ac7254e4f8be6147a721c56b09c1390632d85ba9c77560c9fd4e378ae6114425684a29c5b3fc47b74ded8b0a37b2711c2fd0bc537b639d8ded2675386e3e790209c2b4ebc9b893c49beb16143e391b49bdf200457a4ded8a3e19b41fe84a69bd31f443fb4dbb961a4fec5724dad8a3a14640a090be9b57329c9fd8c32990f321c9fd8c249b3b17543104a11916222ec4388a109b2b329c6199457197533f61cf86e119f9362e9369099049209d24f3c77f048a279a6c4c3a92a651bf62d086fd0edd361613a8273008624ea6bec57729dd35be277809c813f18e404f4d6d86722caa6b5cbf317c60cbc5ef4d678ae6202a6b1cd63185e32dc3668ca29ac7422461886c318512a3e2288a8e9ac321fc80881229abb)))) (q (q (ReplayFast.packedGroup 6 0x2ab4155808d1b6609d457782370672042414380cd009a01ec58082b11a01003618b800d0f8e05140dcc3bd0b6214d48eb87c10d06296a0a2c7c714be158c04f81452136161415087270cda0dcc4a084af0b02302c28c880d04fe4fec083905717c105163e38a5f128230345f28c0b22f6538440d8be11f663c241a9827f06e6041c4ce409f8f8e46d4394908d069a14d452c85ef0ee1003618b877d001a027c1de82a7139a49dc2c08245077a0ea41cf877d138a545c05188671f7e09bc77a8d471efe09940bb80c113ca1ac45498010813f00341d4831704a20e2c04f81450bf216144a084af0b0226945f28a7d066621a4436886b138a43e47d98833119e1f9405180ab014e0494096812704fe1f44083882511722f847e0914c828b2504608409f873e0eec81089411822303477b832906720cf45f08b5705560684116918d233a407c1248659265500361d48317073e158c3be8145077a091415389cd24ee2714a8b80a310d221b47df8d4704de3bd47d98887119e18fc3ca878f0cb2279c13f81070a1616146b785bb28ea153c81e9017089e19b4342809f001a0a640dc8f39041a03dc254846f0d320f743c88f05243d142e257850aa4ef0a9c1229441259e4b6c936c0852101142e2c08451054e09141de83a9073e0e2c2b189c52a2e43e4051886710d221ac7df8d471dea3dfc7fd8fb3110e1f944f3817704fe0304083919313ca19b427786b30942465490c921f2496142c60f914318e927361538245077a0e7c00080d918323efc77a89cd14760bf40ee8764828b0ea418b82510716158c0a285f90b0a25042578581134a30445f28a7d066621a4436886b138a43e47d98833119e1f9405580a7024a04b4093827f0fa2041c41288b917c2442c8a6cb570c1a19243aa819f060b0c1410248b9982229f443587e510d22134199838b058e3ed42b484cb212213ec38086b70ea251c430688b88bf3250492e8c0c828b0c5c8a68fc5028640244df873b1f6a05142fc851ea29b0eec1cf89411822303477b832906720cf45f08b571e930aac8a64ef7928230444d28581095e0ea41c589c52a2e43e405180ab014e219c434886d10d6049409781290fc23dfc7d988cf0fca05dc13f80c1020e3bdc5f0834520e625bc79b4ef7824a30444d28ef724da2d5a77bc2ab011a0d2407b8991098110c626584309d370d24a0d43179d360c5c93a8f4923d63bda93ad11b158949c617e91d69e93446c4a08ba89def452c5628bd312822ea41de8533177245ec23a83310656206c5a88bb31f664934950827f0a6a041c8eb932105f90c5e74d838b1dee452c18b8ac50b02263c28190210b0a0ea42288941095e2ee45d48a7d06660ef4a5f886710d6271487c87c10cda3fec3f280ab014e04b4093870109421f5443e86050ea93bde88d8bd6862f452c562858117ae2f4c4a09255062e2ea274dc7c70716158c8a58ac50b022f5c1d4894117523bdc2c2846b177229f4199886710d221ac87c8f7f10a63ecc3f2812502ee09fc06081071e921eec5d992710e023a6c3aa834f0c1a2d42938c585095e49be81e866d0a313a6e1ce83bd0efa1c043d887370e623a6c9cf82f10b760dfc53c878f26553d265e8856909963c5e848896f09f511ae80489bf17a211ac5d94ef7a2962b144a08ba90f8e2f5c2c08bd324aa0c5e77b8bb3073a0ae41a28f17067a2d4404682a9244e351469c8a632a4204fc7a483169e2f0ae41d4838b138a43e409290e51a721c0478b4ef7a2962f4c4a08ba9095e0ea44c7858107160ce44e2951721f202ac053886910da21ac092812f02523ecc46787e50fc209fc0838ef706922d44936c60d0eae1a7c935c6750cde271a77bcef70e7252a277bcbd3132213045e6840f1ded14ce8da8729211a0d3429f85350d0a1a0c29980350dc252b43cd4f9586723e52934c7e1056a167a3c6c3990d9a4fec7ea878c84830e643ba82b102121b0416986cb06d20c1c12081c4a26f15948bb4fc185563f02805d05910d23ecc13f93fb020e3e7c6754fc183420d3c7e04fb598222b6c6058be108d70ce49fd8fb52a2d05167e2866d137e40241c583a7078a21a44368fb3119e482c13f80a3020e487c0a2900b08d62d8c9fd8b9288d71834235500b8e760eec1cf82ab0692402c89b81d7058241220bdc38b22f6538440d8f7f18a23ecc43386e504fe041c389817b17351e6629b865914761e6452d86b4a4cf0e2c505832b28aa2cc291ac7d50fe248d292ecbe51822492c56d525799ea2d149258c7ea4ab2f5c562924b1771442e1cf82ab069e26f2318c12d228e442a229c4530ce2190c1208630a4a302b45e2524b866611d291ed22b07860e9c56d514da31a0ae4124914ca4774d7c8f78622a46f3acc07a8efea45313144e85221867a2d8a90fcc4d0222339a90dc1810306217a90ccce527f6312a026c09503da0aac1a4808d1b3e00a48a3804ca42f15f41fb4651a146204c41e83950efa19448a58b7f05ca097488891e7985a08dc1ce90789e2f02b45e28bd7158a2d441c583a9067a3c5a78dc679187927e62bc91e68ab719ec61e44ab8ab6114425589f886970ee40e8834b031251ca4d3d477134d385e80c8e169c7b0e6471e43d583423ec478d937107a9019e033840e906b0cf441a44f3a7f60cdc2794443874e0cac1588443282d446e2b18651015a) (q (ReplayFast.packedGroup 6 0x22e4588800d010a22e465983990c9a158478d425f869e175c08a820e84bb0b943be825d23ce097a042c00d11722c444758085086e247c15385630b061ddc3898c5f26b232a421d880d05c630b43ec9191120e242c48687e710424f740928451095e19e43ed84a109860ff428f851b0e5614d474042e3a7f63b0c1718ca0886f2c440428b7f1962183421b871318be0cd43848d4d12121f943aa44379962158c5888bc524a2554c328880d27a2317a042c563011a247c21b8355010a30b48c88863920e24347d988212046233221bc08b18be0e7c154808d03da09ec2c183b7142a1e943e68cb10e124d6487b8d4d195203044838909121a060c7d98855104230b4a2093dd10c60ac43dd8ec30212282404d83091942041c01880a303961e443188d531f7e03dc21b8dc4923f446c5e248eb91722c444a08bf0919b4d5c76148b9a65a003242bc5830716285a2f0c3ab20321782389d34f000110ee4aa843a89e70e2c27940858dca02142eb88570e25060e26985d683030e2c0c08183150627b41b488ea90af006c01144ef871623620dcca29202651620d2c61b034a08d20d7c7c7037102761cf824504e23efc1de877f25b606bc04e86850d0613bc29e84e0817f1c3c19a8131270e215c05f4823872250b23a6c2b9073e1ce413e81850e9914ce3e3853289d30d4c155808d09d1022e15381d12636247c1a4808a8f2b2ab41988b008f1b0eeca4144e989d245223b9c92123c11cb6040802483570d3439494cd011a0aa4a6481d1263608ac4fe893501a606ac01246b19bf20ce45cb45f9a56e2d0204fc3a9013d022e06a80d3011600922ebc2a7048a49b22dec51f1aae16f47fc4305860a1d522e3c7391b3916c62c0850b819e28a20f3c3bb205e41cc0f387c4862f18343aa4287810247ca106c7d52481008e08a811b00490036006802319662c4465a85651282446c257858117e22f14153820d18be0ebc1cc864d237623d447e8f7f119e05dc0608fff23250836659911b178a19346a3877f1f4630b43c68ca1095e11441cc87752376233447a88fb11fe0f747fd88490fca1fa441184c326de2dfc083820d045b1ca427e84f905a214d481e420d996237e4362860d0ead008e006820d0ac6008c5a18b450c9a42844f788f511fe240456d8ffb0fd221c412282a71a8e16249468b9115de4fec5989009167215e441186871559008e2b183a9128208b401189a319ed008e2c0845100460a1c1d4838b062e4b242858329077a1dfc15382450752158c0bb80c123260a642d8839b25b6171c63e83311732074c2eb45c7873609143268d4725f64a1490945b1875205d40928c4f183e19348bd88371896130c8f4450b854e0ea41c585630786219c4348f7f1f663e1c6a3817704fe42840608107189e464c49484ee862f0ea42b182c7062e0ca49f5832b011a31f485093f111fe206c3f48175268209fa18bc3a90716158c1e190f910ce21a40928f7f1f663e1c9fd90a119d231f47f9946e850f0ef43bf82a7048a0ea41c585630f9e49dc1e189c510ce21a40518f7f1f0e05dc85080c119e631f48c9829924961a0c0de8cef0b0a17b43e08ef50e020e6c7418c4e80470a9c1d48563050e0a4c01189a3189d008e1a682a70b020ea40118337068203040bb881b103e4fc43f3831680471ca41de82a707520e2c1e189c521f2219c05181251efe2174190817706da03040119192850f0ea41c58563050e0f1218bc82317310a1e1538581095e0ea4433886910da3dfc7fd8f87119e05dc41190a101822e6467991ed232508b61d485631346304a106d2a30ac649d41d4911b0b122f62006c00d162232d42b18941223616045f88bc5139a0e7c62f820d19621f1c538814523d6328461694e1195108361cf877d041a30b46b78ca922f61d04387881b19423ecc45693db221618fc5bf82e5066a279c157916c841b0ebc15387bb1256328465484cb0b0a398c026880d1efe05d40bb817b824a030428e87b1232501362b48391073e3b0c0b48107014613ec3c78fbe801b00345a294d90b02250488d8c1517b6013404f8c7f041a31443728353045a4eec52f8d1719d619640bd8f2719e108b688d8bdb041a31441a98941182a0a9c1168cf109a63ac41988b9b011a29cc8c481d301c508b61a9839f02f611d46758331023e29d45cd420d865611d48058cf0813f0e7c153824500020a4c06080d901aa034c60c8c5102ee09bc4fb8f7f004a219c0d1898b1735013688d8bdb073e2d144a08c15054e09142578a9129b20e2c2b187cd19ea013463f9257066629f467889c521f221a443580a30156029c09681271f66213444387e51f7e09bc3e8827f0c7e06343ff810722e60f7404f8c5102263f04271956f1735027e3dd947119d61adc2b485c6809b0a9c3968000801b0c5c1c5800d009a1f1c52f8b31028a2bbc9fd8fb310d206e40a28aef15b6027c1d39481160105163e38d170dca0d4c32c8a5b0ed901362578451073e0e2c2b1877d1682013456d83bd048a0a9c4e69277251a2c041e189c510ce21a40518ffb10a63ecc4438fbf04de351c13f8265020e0abc0a28b391ade151c57793fb1cc646545984145854e09141de85790e1e53ac0de87650ee60a62026c4af12960e2c33e83a7078a219c434886d10823ecc467920b04fe45a434e8fbb014602ac053860b0c7e) (ReplayFast.packedGroup 6 0x16ac39293a3020e21a47d981670abe047c6724725801a0e2c03c88c30b56510439245ab877a1f1ca1885ab06020db45b882fd1e5600d25b8c7c70daa4112392c07907160034461810707520efc43388691efe3ecc999817702ea01546b78d810f8e50c42d5816327f6028c05280a902b250c46f28a6f24322dc4371942703da1c926f2d431026204a44f68c751a021b8ca1387258db218922d5c5ab0d0a1c926c0c3a907160efc4338f7f1ade041c4348fb3266605dc0ba805510da233c426800d02ce058c294855f014a02a4672815919da06045b881ed0c1a10dc0c782dd221e18fc72c8e690d6e03d494b86289adf535c60f4b7196e22e5463c81271a012dc609881291a022dc26a9c367286a0b72680c1ed011a0aa41068d9e9187041c1d4856b11863374926811f19ca157ca6d816699db31ec8bd8cec99cb339c63a924b19c9337628b94a491870ea41df873390ce17fe7bf81d922f62a0a03cc3a9274617fc03c839d06de041c1d4838b10ce21a47bf8fb3266605dc0608d1b0a661ac42ff838b020e003403c839d10d23ecc4338f7f07524ccc0bb817506de0304299812510da20cc1b681591a36041c1c58ed3234606f426b8cdd0e66227e9fd8ce68e674fec44f8b928bff01e41ce836f06da00341d48a6d274607642be83bb0752219c7bf8175024a17fc194833906421ca453945ff875207642be88671efe05d40928177018221ac3f283bb02b20c7419087010e5229cc8a1811509ae075c1568eb089af045c0c3802f1a4d045628b8c0a80f30ea49d1800d020e0ea41c5886710d23dfc7d9933302ea049403c83bb0ad6047c08a834526ca41cc2ff87330b6e331c26b8ff909c21ecc22d88c299c731345b188e78c1a10dca1a875683b3145c60640798752219c7bf838b020e21a47d9933302ea04940bb80c1001a15ac0ac82c103b20c1403c86b18d624884626407990ce3dfc1d4838b020e21a47d9933302ee03040ba8125060a443c2b58159058221341dd8079064253341578379057e00bc693818711ce33769988c4891cf0b6c16b818f172e1b245c94079875215ac1c587390b6e331c79587a300f255cc49680a3276d0766006856b0752219c7bf838b020e21a47d9933302ea04940ac82c102ae05dc4268a6d14e60ce40ec42c187761f1c394932310ba42344738ff883b30eec083800d19ba0c8419182af05820b5c16d818f0d6e177c99186570cba00d42fa81d9055a40fc5cb4cdd8776041c2b585b7198e1e8c35b82db055e0c748018cdd1d6e127c7574cdd855a03d410b9573089613d2663c6570cba09f260cc38917233dcc6284a9387124b5a541c51717c929ce28b8c1094db145c5f04a5f8cba390a52dc60b149b12cc3504a1588c600324fbc2b90dca0d1c1e992a893e340a45a249a38bc22f924aac5e11819247e2db87c0920b0ee448248eba1520c9a466d12f048e008a45ccfab27f64e245f24713982a3ba467545e1a62648f22dfc37308770de415e89e488630b1c6f243e198d204c466342e394da0f0a006c00d05b22ca464b8ce1071a0b8c2188ce30b0610ec63885bf18820e6c46c9359180a337415383e1134d16fe21d8c710b0609442df8c968877325c21d8c4107360ae41a28d3f0f6910ee64b838d087630140458b8f066e385a21dc583192e0e3446c443185c6325c670877f087631c42f08c41073610c41de82a725b6269c2eb8331171d10c62188ce08bc33384171843b18e2094464b85810b7f0ac419583a9071a1dd4526905921f2219c434812d1efe217c2cd809b02ed10ee3bf8c9707520e3421882a7011615941e291e3245a21a462086b70d9a3ecc92d8cdb02ce4fd48ea4431992e005c60242e3992e0ea46709137179d0b660068b29001a325c16c8ce30b060e2c46c8c0520522f3c2f08c7126b2337417183e186560cc46208183171d0b8e2c18a1685b3003416c8c9707521df41c582e3077a27340d782a718e2337c93b85810446492c87c886719ba04947bf88531cc635bc0bb8c41018210ea171c35d18090b660068c97179e0e241d48a4d1482219c434886d10d63dfc7d988cf0fca0b641de82e30b0205dc0ba80c50e2631c48bd8cdd21661614a5f8cdf0f821a0c19987010bda16fc2188cdb0abe4fec0b48167188202a43aa80031fe21834305882510ea176c2ec819d07c239c2389c125018214cc66f8305171e183419e84370eae18fc35b879b0ca214ea182c2a91d350b8e16c800d192e2f3c520886b0fca21b4467883310d23ecc43388531efe0e241d48a4d0f8e337c1718c7122f60ccc66e8713171e18342c0817702ea032c06284370c8a070c6208e8b19b6157c0b482570609070e199886d106621a44268389031e0ac41028e5305ae070c4e189c68e2745ec66e87c719be29340f6808d055216040bb81750182032c0628125024e10ec620834f1d16367c66d820d0abe02a40b4443b8b0a1eec1588cdb1b02420a171c7c719be290443587e510da233c41988671efe0ea41718b8f0c1a0cf42c0817702ea030409284370c7e10ec620834521ca19463808754887704943e38cdf067a13cc0c78cdb040a15a40de896328661d5a21bc60d22a2125c34d42e3877a0aa41a4858112c10b660068c97179e184460242b39386167c4e382b305b1021619983a908860ac408489c30ef227c4386859e801b))) (q (ReplayFast.packedGroup 6 0x5a405181670216043c08388411efe03146c180c90fc2094c0ba852f299e0abc15a82d71186183488981bf0ce219dc10281930b3d0b5e1ce856b03da02341a78a63041a0bc46c38d9f1b721e3c53d80f52175094e2af8fb302ce043c4208d8304a6230c3069113037e1d543388677040a0c0c0c984c684a704940838197811a488a042c3a919ba0efc4338f7f24fa0ea466e83bf10d61f94434884d1f66219c42985850ad629cc6c18a6d018a4fec4d181150562132c0b88107021a4f1427d86b728e2094c0cb80c908861dec04242538b0243e409290910e0250fc5fc4171909a3ecc0b3816305ae0b6c294825704a63c32004c037071637d44df83a92746219c4208f7f1f8a19b439d8585001205c4843812521223ed2004c3a9274621a47d9886710823f14336873b05f2161428187a52012050c7da82390506030c06489eb02fe06f4157832310be0ca41a4852f0a521de415690f902ce05a46a480f9015217ac004871c86fb1b7441f82fd205e3cac0ee81848427223409289630e4a3e3c7b390c305f906461a4819080f30ce41dd81071aa60b741b6836f0d6e0a8c3cd873f12c6053c18f406185520d243168eba806f00342b5838b00f200dc030924d04260df419492cf011a16da2ffcf8102ed16de2c083a902ba04942d7cf8102e90f861de839d1a7a0c3c9d4437d8b020e741d4800d0ad60efc433886d10d63dfc46787e519da49f40ba80cb018a0604473949683030ea40f682a9011a0d3c6a18e291b3e060407c802b0419084e1d4873327450186006806119ba16aca204061875200341df886710d221b47bf8fb3119e35bc9fd85ff077a16ac6768ce50b0249f406580c521f2030410982a900c20dbc14c829f03aa19b4341803d22e20f8430584b30d3d084e09283570e9226441f08629096648da030c30f0b5607b4154808d04260182187cf8f0ad61df434186850b6e0bf423c803d099a41743db85df09fe0dec18742139f1e0ef42b5877d1e56084c14e837906fa075453c8479007a133482e85df09fe1ecc18740618752350c7148d9f03020424086820c806f01e4006838b006e1ea419483a900c204949d188671efe16ba030c949073a431c15c939f077615ac9b290730e7216dc13e955f06fa01840ae47a9873a0ea41df88671efe1ea42c08175024a3cdc50186ef107d1ea64338f7f07520d1452381d88b5f16040ba41d985720e741dd81d9276a4d9400585ae83b30e741dd856b23420d0c86390730422082c2db8cc726fd00de00681d90b5600dc19486b105ef02340e882a929fe08cc11585d505fa3cac160c27d1269064669c836d011a074415491e5046608ac2ea883e806f16041d4838b077e4b741d4800d03b20e2c1df88671efe49f4060886b0fca21b44678885106621a47d985ab00f215ac092805505820dbc68d8037189631344e48b630252031421b860d0c7e1d5c35b879b12c606f4102819104ae1f44aa981630ffe157c089403781820dbc68d836d024a00342d583bb05ee00dc90c8b950e9210dc0c782050c7e06f46838963064e1ce44c942f786de346c1b685ab07762e5c9fd818f19ce1d2410281bd12c60c9c151888d0e721a0c01e403781820db4092800d077615ac01b860d031e1d5c10286b7037a258c1938cc70f3500de09480c106de346c02a81250b5625cc91480c517261d243ab86b722e222343148b8912c612cc1ff9003085e10cc719803704190b0609283a9001a07641c583bf10ce3dfc93e80c110d61f9443688cf0b5615ac1608ce3024a0ea41c583bf10d61f9443688cf106621a4426883b1f66219c7bf800d03b216ac17c80790ad60b0444d87a914de48645ca87490b02354c0c7820902ee0434084804f1102031417b489b8ad60b042d583bb172e4fec0c78ce71f1e1d2410281bd136a20fe2b585b71e5609f23d4c56b024a0b042d583bb24521c943d4860d031e1d5c10286b7037a177c7b383270cba25da3d4cb930e921d5c35b91710bbe2e2431f8a4c8e93180c41f8a448e4b15ac39c85b7198e3cac3d186b7007a1d5c3068b928583074415489050b6e0a720ecc3a9001a076419482c1024a1c943e38729236a29b4a1b856f146a0452392c12514e60ea419c93a31f96312a160c329077615ac392872905811c96536833914e507661dd83a9001a15ac1c583bf10ce3dfc0ec87c70e5246d42b7834d02ea0494160d4290581076653683a907160efc4338f7f0e4a05d42be81d88e4b0ea41c583bf10ce3dfc0ec8a7324920ea41c583bf0e92049402a836d10da20cc1dd80790e4a043408487a90692230c306818f040a06f44e783268f5303146c1812507760c741908991037a1ea44618a4511351ea602a81ed011a08346c087b11b711c964348fb302ce058c29480a5015212140ec81290faa1fc43928349055a230c3068e1d221238aa392ce290e4a1ea41564749801a0ea41c583bf10d23ecc9fd886d1066219c7bf80790ad6076453981150afa49247c7817500aa04a45b8810d1b0603143ea87f10e920d2415681b5118618340c78fe1041249943144749824a26443a482ad0c5229147594749824a1d226c1c517134936066cf8db701ea125c6d84b7187520efc434884d10763ecc0b381631aa614a405280a9090a083439283491187145c5ab47259c5203bc6c14079875200341c580791186) (q (ReplayFast.packedGroup 6 0x34c06a818700c20b2c09d8025010e0fc4024807901c2060203cc65d198e46dc4fe82a906920bf449a406181aa034c0c385ab16820ce44a5856b03222ab43a4818f040a082402880610c7e03640709165030101860c783390bca4f848d88367047a08ec36382b280b7002400680570b562d045778339078e21b4467883310d2213441d8b3924522cc42b58061155a1d240c7820500b60b2c09d813f00f2060425f8b1d220e18a41ff80f51d9501e631f91b7086e054c6fb405b837a16ac13d856b00b601e408a89631f1e0c3c41f8f66822b341c44689930dda1a142e6405b831e0ce431f8cc7236e4f8421b91b1047a37cc6fe86c700b5015e004800d0ad60e2c127894b15b60e9c11c8115058e49344df8e8b168217e45808b31044619f42af954b10ce0294420819d1492015c1414115849e0b5c9438009001a0e2c5778b0105620cac1df886910da3ecc0b888cf27f6041c5988f9f022906761d393a310ce210411c8283038e444c43688cf10d220ec7d9855f2a96059c054810b0fa220940ce86450c96071412cc2b5098d06769f0869b0c120672127c009001a15ac1c58259249a093c943856b15b62ce45a08b010bf208e4387822310d221ac7d9883b0fca18bc58e93171662157ca4381671c0a1adc083860d2a7a2ab431f834f064f4bfc9f0424f8ad60e741c58b6d068a2b6c59c8b310472157c262908910d23ecc41d889702ce05a408380a31e6e431c35b818d09ca4f841ee863f091a15341278d8e84b30024006838b05ae4a1c12c830316722bbc9338b0086071f1ca188a710dc64ec41b6836b208a195c11780350f7e17bc3b44259a50e510412c83be85af0024006856b07762b6c57783a704720b5c3e38729211a0d340c2866d16624fec4068841050606f418f836d1ff2425c3b842d780122b6c1c5800d21120966434886d119e04567d98adb15de2d0408a93fb0cfa2cc412c82c9895212fc7b4860b1639096605182590c7e095c2448e7907ce12cc58e42598d3a1a6c25986030e922c740468d048303122424583f108ba0092004c58107163dcc1d4800d00120b5c9d188671efe05dc0ba8055024a21a47d982c90a0609641c58a911d1633ac2af816702d2041c07c810f014602943ea8807026e06041a986e502ba0bcc078808d1df1060617c83a9001a15ac9d188671efe05dc0ba805510da233c1ce87cd19ea3fe4199863f030210dc5cd42d78b020e2c7b982c904b200241d4800d071631441938c7f05ae0c0a193ca91075215ac158832b077e219c434886d10d63dfc7d98171119e1f940bb817527f6041c02a8ceb1f3e4f142658cf519a613ec259860b018a1adc34f86a113861d4433a866f0c961c142cf430398a20ea42b5838b02860c9c1828ceb1736132c4c58337031e44344348fb3060635840c284bf13ad0c0e3e687491cde39f40ac907c8593096400483a9001a15ac1c5830305924e8c4338f7f02ee05d406081251ee633c48bd8c7f07720d1415c8a03060a4d9495481dd0dca2392181c58328710b2612c80090752003416482d7818217fa164c38b1ee630641d4838b06060ee41938ceb05920d349d182d710ce21b425484bf1efe20cc4678cd302ea04941828b9b066e063c30782050d3e06f43368fce85930c0c1dc83a919ea4e8c19c886d10d643e441987e5024a0c14164432787524fec279880d17363dfc99c830485af0c0c1dc83a92746219c434886d10d63dfc7d98833119e1f940ba93fb024a33ac1828b9b066e063c164834d0dc60b5c36c8cd30966183c7f58e7885931f343a482c8860733c462882f1941631fa16bc337014603a421842c9824a15ac67a8b9b0eae063c35b820504121e6c3cf81bd00e219748db836d063a0c9c84e8d1c84b3002428b8a92830b0d34a188a60822b3eccaa981630a520b2201bd3af1b59002601b800d00120454015c02b0cae197471185bb0dba340a015c56b2a7a341c72186ef0d0a178a014c2a9011a0d3c6a08d9f1a0200b401580291cb238a412c823705c104561c581852166140c1d49441077e219c4348f7f1f66065c08a927c832f161426581c3020e059c2928175024a065a0e1c4cb0ad613ec81b86db1c4504561d49441077e21a47d98115113e313208ac3a9077e219c7bf88690b0205d406280cb10da233c08a8c4918ea29741588171021a094c5c9860d086e19140e14253824e0b5a08ac3a9077e219c7bf858102ea0314065886b0fca21b446788691f664fec2af81151392059c08782f104a62d8a178c12713920b5e0f682a9011a18c46d34197a1221cc471181938dda34420c2c56b1f8a1cec341868503260ae40c284e115361974711419387524e8c4338f7f24fa0ea481093a310ce3dfc39d90b30a0603048048143060a160406580c502ea1ac49d1886d119e20cc434884d1f660be408a8c491726339c0c780c1077a183421b82050c7e06f41938963055e52ac2ef4115a7f6157c4e4954b02ce02a4042c10b14a5002601b83a9001a15ac1c58009010a1f1c9268a6d054233741b583bf14e221a4a2e8114810b0ea404293a3270a219a042c08514e6064c1998a8283273a2c08a855f07524e8c4348fb302ce043c083886b0fca21b4467883310ce03146c189a30326160406590f9024a065c5ab82538c1a10dc3aa86450c961c3418184c683273a2c08a855f1f66) (ReplayFast.packedGroup 6 0x2420dad20521f61a2a0d9ca131969064631c893082e30e7498c415981a6483a094c2bf022e458a05cc395222100861ca91c8801300245e2802100122c42010c02100120644006856b017204a41a986e50b5655ac9548cb50c7e195c32e82b918be4d6465484eb0ede180c0ac4129801202e45bf800d196218340b88029005604a462f8ca9065245ec3878741103a32843f293171382322a0b8c56b196a018431f81598cf2087a094c0290056317c65483350e1e1d048b69315194102e6006856b00120d3c05c86e50b5655ac65a86570cba27dc62f9359025232a205cc2a9069e0234006856b001232c405c8cb50f9a01841e9865718be42c438481d521ee08cc0608a6a81730aa41a7839d0efa00a41de802b18be32a43a08ca10de2047c0908d3d07c20de41bd80d301aa384203cc55f0572431c17781070d6e2542010c009162201e40c88009001a30b42d5838f196a0edc2c180b916fe063c0108c5f27d60ac44e58ca928fa32843718f9f275e041c64581710cf2183c483881b10621ebca53820480430024616838f017200341dc802102b20db492781c31fde123c0d981b5236e1bfc88484890016168425f84170856322a0e1cc2d16fe06160c78e5a82b30d345bf85ab196a15ac61691a905120d340c78e59071e203441c93fb19421b8c8268f8f1cc218fc32b82d304b6062470e8237299a05640c34021801230b41c780b916fe063c00685ab196a00841b681850f2e1e4c0e191f7036606d4887880d001e002c2d493fb194106161a683b90b5632d42c183b7030a50c465093fb101a3dfc0ba812510ba3b4c0c582911e55070e00685ab196a1e5c3c991f7101a4fec65082230377322c07a819d896639d2010c5ab196a30b48fb834d07722dfc0c7838f101a20e49fd8ca10dc641347c7863f0cae097412d8189014608dc3b786d920fe3a7c01040b9801200342d58cb50ad630b405c8c5f033a06ec834836f06d60ac4154808d06aa16ac65a83b7046a08ac30d8615037a070c0e38ca1286e4ec438086571a2632a4098831122f5071e1588583076e4fec2af880d10c63dfc0ba926301820a7c33687af0e020bfca58876c83870dbc1b5836d0b5632d43c9875d26b24dd4654880d15364fec01a8ca11e563e7c14b84d6833b002400680b918be16ac65a856b185a06740ddc18d1fde4d6465481bb19421b8c89641bb856204449fd880d102234bc427419d855202341aa800d0b5632d42b58287046a186c30a897106021e3c32b875d006a4d641618ca9153613441b9837926ea20349fd8ca11f3e286c0acc0d309ad02e6154808d06aa15ac0e8922728ce08ac30d8fef037602e40ac8f2b0c6618e42464159869600d203cc00916220644004800d185a32c42b5807918be510449587bb19523284265819302b20aa45bf83570e9244340c781c28327132c0c985850bc6388c39886db006d056665887bb19420ac41d7838f0ad632d43e687091efa46448b780c112120dac42a8ff90f3e0c2432b81bd007a0a742fb8eee80f300246588c2d00f22dfc0c781c71942084c0048b7f185a37e4658860d031e0674006815b02b208943148ed8844b12fc1f391710ffa11343768622842700241094223897e4a5a109ccb116fe18346168df9001a03a407a81c51cea070c2598159243a322a0e3c6c902224fec7f482dc838b3fbc8db9572838703d406f8df71cea39a424b84930c5239b47339063087255ca03cc00d00120d241548079196a4c141bc94131ef901e61a4808d0552074411582330baa53fc03c82fd1a0e0b020ceceb3221239620cbc335062d02460488195897e03da0c8c0090a2e2fc20c0c517162104a627587d90ede185401a4115822a223432b865d0db60bf42e64009801204a45dc8181142a2f3c2b5838b158a06445ed858326b22f4c33c8f9306520cac199833117662f5c5a880610dca1f6432b865d006a13ac30a876e83232b145dc83a50b562f5c92a822317a6219c434802b1efe3ecc5d98197285504a6004838b02523dcc5ed41298012060450a8bcf025200a45d94129801228545e781810b562f5c1c58ac507520ce41e188691f664fec5e8858110ce3dfc0bb80c50196030443587e510da20cc87c8125131e11ac0c88bd316a21d2409487570d6e084c0de8205032a0b543e890eb12590606004813397520e9c1c587f3158903660c78aac80c30e74ab58fac80b712cc79640298ad60d1415c80292a7a4aa46638d4480530e741de86ef06f90026014800913e1015e027820c80530024006838b00ae0ef42d5894b1682016c9468b010bf24e8c4338869113a20ec030802b167215e4387862f163a4c5c598855f1f52552c7028133025602943068029155901862d58b41251a4e8c43485f916022bbc15887bb02e22cc4083806103862ce2030caef0bf22c049468b410e1e229c3178125163a023c25f899107ce45c41ab82250d6e3e1202dc009001a015c2d58b4100b600ac0a1900915de06445988339155a4fa41b084f280b7002400680570b560e2c5a0805b073a0d1415c8061067a2ab4154808d1a8a489ca90883e80c32db4598855f05720d141ce85ab16820f1c434886b1f661f940b381071e6e4e7c35b883f0eae35143068aac80b7015c1c58009167200342d58b410ad62bbc19c9229078e2cc4434886d1076213441988cf00b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10ae4498a1e882f1bc49ed8269264d0f862b983d38962161a1e5c54b27350efe7c38fb3073234249b7878b0146041c31f8eda86fb19f44ff437b9f822d6208cd0390232040485743678962551a1b0c4bb06150c661a88318869712fc49140618ad61984030432790760c9a18cc2ab07a90c461238d26861f0ffc21743098e0e5462180c55907160bfe25a88c085db0e9c16ec38b1f150b6680290a085af0e2446c41cf83420e6c17690e9020e1adc0e742d38dd64cfa01bc585201e1c9c168803685930ecc8a9423586fe0a6a0e2c5650eea3914521943b2a9506ee2b38a1a836b0ea427940d99cea46dc73c400d81b207141538bf116220024659800d0c7e08d2006c1c5055603d400690df27ea03641538bf1162230b40048cb320b6206c7d98f87036a39441f381ba846b416c1e5881a838b03646168bc505920aa45bf818f001a03a407a81c51cea12cc11a8c8a85970e4c3ba8786859303640c0424987761ca41a6823d8276512211ac00919662f143278c2d07260ad465081b51faa092206cc0d9139200246278aef046a08f412882a705562f849f586b10a02312c160c57d050f0ea4816886710d23dfc0bb871b02e908f606c8009189e2bbc2da8bb2846b0364004823d17660a9c11a423d81b22bbc1d48009128e313a06cc0d9050e002419b8b99168600241548c13055608f2143c00901b20e1c5a183a90782219c7bf8287054e416c60942bf869a0572143c0d900122d0c004828718260e1c1d483c117b20aa45cc818f10d23ecc9fd8ce9001200340e280e901ea39d42598cd1056b417c1f3845b09124f0436c4287801208f63088bd881b3036415582a90479093e22783dd0b7108f61c392c1078a21a49f892c1033b0f1c43488671efe1dd41c38485128e0a1c56240d981b20a9c96080d9001a0a9c1c383c510d23e1c833886d119e3ecc433884104a21dd4231848524be3e64684936f0c82191c360803102120b3442f8097015e1fdc3e888bd0fa6072433b82850192093c55640d9833a0e1c1b183a9158a2ab406c86870c9e49620cec387047a0e1c1e288691f0e419c426883b001a0ad45628aad01b22cc43278f0706ce1adc0839171038a03d40ce8b1c856b0e1c3ba83c510d212144338f7f1eba0a1e2c0817502ee097606280550b35093e56d8b3124be3e6431f86b70446225458e42498d9a4ab211ed44f078907e6007800b029107de0fc823d03ee08046cd423d9d5207d46ee41ff847a07fc0fd81fd1bb907fe6da81ff1e1508f67358e7b040236420fccf0b1b6a07e474b423baaaa371a06cc0d9158906065e2818117e108d66278be1185a005c577422592423c5210fc375049217b2109d377055606841cf8ff90f3a345469185350a7a1b7497a87c30f8217dc01a41f18efa478a0f0c53d0a86247c77d41c386ea0de41a4831c817f0dd41a2814309a624447cd81e11275027e09f813b01c5002604f80bf05b2070c004839f0cc241346a78009073e02ec33092150426284c5f88be116ae07c4605421396222ab45778b3103e30eac27941c38012202437086d5073e02ec33092150f4a1a3432d803509021d843b1904d1a9e0234155823328ce06f400482ab14ae08dc40486b7073e02ec33092150afe34dc33c87ad120e242c7d98845036a0a0c56d8be11172302a0dacca127f630b205fc09f0f4a00246f582d8813f02fc04f8cb4817f02fc04f80090f0a3ff424082d8817f0b6404f8cb5001220242b580bb0cc20e7c90a848119622fc40da8c5f03864f6c6d986ef19422dfc58881bf075a19f42c080cf017e0a1465488471082390441088cb02f23eec09284a92619070e004839f0cc202ec90a8bf1036a317c1d6856b0cfa202435b9441185a0e4458880cf0386295c1398237031a51c48d5884a8387510462f8cb100120aac1ab8b7f037e183471a91ef20de425474c41b5801212041cf8661017648545f8856b0cfa32c4404877d036a0eec58881c316da0d146d986dd0dde2dfc30681f1216a08dc41641f18776150c91d81e70e7e35da0e1c009073e198405d921517e22c440e18a57046e530a0e1c009073e198405d921517e22c4415580bb2ae6530c9fa9288813f027c004839f03860b646a780bb0cc22024240904d242a1adc3e38ceb168a22e462841c3813e0b64004839f0176198490a848110121adc2b587cd0716070c58085f916822b6c4f9886d10d6233c3f281f105922c7486f848b0bba0fa422e94871672390453d91fc83870e2c004839f0176198490a81c318f630442f094431b664b3a0e1c38b001212043e6839f0176198490a8463251a09441ae89a517ca49742c0833314fa255487c886710d204947bf8fb302ee03140e18c0b0abe54b40b3810f038f000c87541c38b0a0c64848409f838600241cf82d91a9e1984240904d0f8e2d146288581013e1c4a0e1c1c30716002467a8b41139a0ea43f98c10838700243a281c305b2202424080090f9a27340dacfc5137e40240da41c385b2002424087450f9a273440486b70cc20e2c0e18b3915b60e9c1e2886910da225c46781f105922c7486f83dd07ce2cc426290768387002424087450f9a273440486b70cc202ec1ae81c31b66071c5ab41c3875202ec3a2838b17c23ed419c923d10ce21ac7bf87e524fa1d5c060860b0e92070c5fc41c793c20cf44dc41c38556) (ReplayFast.packedGroup 6 0x6fc9038205040e1924a4488bd005a20940cf433f817619846d9833e80bf3a2c586878515760e544998573096a392c1be805f1b8622c445a86450c96031c0668b171f66233c4df955302ce522457b80a9021649a4263433f96261564187c573096a2a1455242ef888232b212ac1c104aa2f7a03cc38b0ab20ea42bb8e4b23f629547c188b1019603141998fb300f205a212ac1c104862b32101c60b061d070612a81c105de0cfc86a8202867f070412a82ef21aa2b842ba8a2a85df0cfc56841c180c2095417781c104861342270c08d231113460e0899f073609442688bef1a520dec45891b317c513464cf8251137e0dec5f14465896a26b21bdc3af0aee155c2c58f83246222c40968fb30b36025468441c195a20e6c1bd8ad91a5222c445d8f8710e2466431f84e9153e46cc0e08ace86f726fc56783a50ae628aa101c38d04050cfe5fb85571fa10bbe12a833f0b3a2ad212ac06105de09545fa824315bd09561a9846d1a9e15641bd846510020954604446d8dca1f1c9268f091a2e4eec29a83730cb21e64117876b0bde1ef2232c5771a9e2fac6b288af1efe136c37283530f8e25ac2cb94f686f7353c2ac8ad115aa0e2c25d81452a722b82177c06108ca14f423684d106f613cc270851b0dca0e741a982b910fe1cbc09193df05de01b43b7451b871615dc28d8ba517422eb46ae8d648a370ea4520914b10ce25740e78c0889c31b941ce85df0cba195c270437b8ab20ea4694837b1162144c7d98a3289e70ea46078ba7148225740e7886689c30ea41a987d909d61dbc01a85f30a3e04948678f6a89a30ea4372855906a61f1c4d5896b0b2e13441bdcd291f0622ec098837a89a32e9c8a58c0288db15dc2ac851b1356136a232c55915a22b7c55a914b15aa26ac22dc80115c1088e2c5915b116107667bf852d1321018603081d90aee088c5f983a9145510e67d987b487b7015446f8166844701840ec85770aae162c4588fb31f0e0cfc6eb87850f9e155c1cc816902ce2624893925f1f32028c0838beb17da18fc35b8fc104462d54314835f8c1a3d5219fc5770aae162c4588f8716be3ecc3c284e112fa0e348fd8a3f02d20154127c0950b3507665688add0d1e2b842ce8ab5073613cc56782b9137e0d1456c8d3f2ab1073e2bb8f7f1eee292a042c3952aa6029403cc16700620212030c061049e15dc03c83db17e901e6121839d0aee2fcc5f785591a5222bc45888b511663dfc7bb889d1f6620ec44b88cf0fca45ec8aa8be317ee0ae41a28b6d07762fb4262807903b22fac25d81cf16aa183419f81e705ca1a6497a874d20e60494130849f1c710cfe5f78bed098a220c22d41e79f6611b4232816906be1f6a0ecc56b0902202433080bb1e921adc5aa84e50c1a0f743a7848d0e0215040f3407997c62db45f683450ab22fcc4cf839d0aee2e8c28d83952aa6059c03c80a300620294083818d1e6e1adc27283dd0ad60eec2bb833f1f060764092860d274241ca19fc36306ca096c21c90ca83b3041c9188f83024a000c0ec8859067d115e25d84d086f721c422b424f95a22b7456f8ad9073a15c42ac838b1a5222c445d8fb31076225c4388f6d2a5a278453e810701462a7c5678f371f820d3c5b686b7156a431c56b93a322960634262836306ca2b5412d84e5219615ac127406180c20dec29ec24317e9146e5f583cf17450dee1bd857707b6156426dcfd117ed0dee74589bf0a7a15dc600858b117621c44588fb309b62fcc5f38c0707522904866827f24162eac198810701460dea26dce8b137e14f42bb8c010b1622ec43888b11f66136c4f0854314fa2d4c109c34f011a442c1558ebd2312452410986dd20c1136e745853d180226fc5f183af1f0648c42bb8beb0b0a03141e78ba309763a2c5f6858b116a233c44288b11f66146c26d833516aa442c1558edc8a37182c1ef869f093e10ba26dc58b116a233c25d864908a204941e788b30fca20cc45888871f6622bc7fd854b06be432c261851d0a361c041fe87530eaa128426d869122e5152e02a8ba3133e059c0b48107021e000c0518fc10fde20945aa8077033e1834104453d937e15dc25a853d17e615645c5453d896a163c45d88710a962f8c1d7853c8a9727842a18661017636cc53e8b528a8729f422b453d8aee12d42c788af1efe05dc062817511661f9445a88cf11623ecc7458bed17c61564093853d17461204404910b0d6e55bc5aa453d933e01547d983952aa6059c05480030fba1fbc2978be904b3182c52d869f0c8a192c33a825910c114be20c8529811e12fc05fc0771b8d01862698ad115ba2b7c1ce806115aa12ec2c788bb10e2278454f8a7d159e0ae44df8a630f9a43549d18ab526ee0aac0d080bf225e4202030ce8b15ae154c568852921aa2b8403085750d762ad2294c9bf159e13ce1d283330ae64332270cbf50aae1f8c5af8ba288af115c5f144d1826226b2247c3951aa911ae24e89f888b72b445f68bef0aee154c72590b72849115e5208ba0888723b43aa4439889e16e20e4c1c905090b1635982c4882f0ffc798417d915a047c1cd834f082e29d202fc4b50cfa15cc72588af116a21047fd88cf1452129c4ff82851f761a7c252805f0c12182c302845702fa21f41d688c71492195221bc60f0d3d0df625a837c8863342492f80a3140d0d1e1a3872903cd)) (q (ReplayFast.packedGroup 6 0x554c05280a9214632545068085000612d43f782230a523222109c55911623ecca9f9553014a02a485188af1efe15dc4df802b1932316450083af02ea05dc0968003096a1fbc111821300ee023c12ccdc701ea369a111c8b11f66554c054953f0216029409682588133156411185ff15822aec564809907a22b2a04ccac90ae60e6448e880b0ebe2b1c7b784b5115e22c44938ffb113a3ecc7c386470c82059c0b48f99020e043c08584df0d7e1bbc79a8ac30132100c057850f0fee000c45e8675094d17fe12185ff0446156436dcfd117951a7630d91bc8bff090c2ff448587520e643ba85770b1647ec7c188b100aa3ecc242824f02d117fe2ff83990aee088c2ac858b115e22c444e8fb31f0e059c0b487890f16041c01885c50d3a261c5e086ef0c820dec08586bf09be2f0c5db8f3512f2026436d45ff84462f24a0c897e844716741118559166a2c548a58b2d01661c745a58705168e15cc25a8f6f06a60f5c2ff88af074a041c44e8b050dde0ae44bc824927062cf40928025098a143c04383ff164212fc09a471d8aea0eac1eb4705962a15cc7b783d7115e22ec1d2889d10e22c144f089bf068a2ac43048b3c8dff1ddc242416d82da126e24d850e8447088c2ac86fe84b31f7445a88cf04b11bfe2bb858b117621c437f8a4119491bfe37f871d0e0a1bb238ec3950df11c161de87cf0aee162c4588fb32a7e041c457889d196e12d43828cad0e82318c1a2860927962e0c30691bf0e2703d47a64705896a15dc2c588b11f66428c64d8a252a7e042caa980a5015222d446789bf18c60ebc4d6923100aa000c3ee87ef0a5e096464746ff872a1bfc37c86ec8dff15dc2c588b11f6654fc08388bb10e21bbc52085770b1622bc44e8f7f195a13148bd8c6312f204942878f8304c20d9424d90ca8ddf0d4c3ec8727201e1a1434182fd0dd24f243b742238ab215dc11146ed9fa232ea370c3ad11491b6e09284030a1d1b5672a83c48d9b1cbc54a46c98fb21c9c807929b05f91aee0e8891083b315dc2c588b10eea0e64405848503b1182615c8d450c1234e21dfcf87233e0efa359c82f0cdd1a765e09127178d1a465868abb22062c4a2a9d127158d10ae62d8c650aa610ac68f4527875e04c44c185271f0519c633890331b7119c633893f71cdd19c60fd88f11cf919be15c938300460a8e0b09180841719bc1058221054629443b7466f853e0a643418211045e1dba32acc370ab23f9a2dcc221042216e20d3c1a71d0919268538c9c82af154c69484c5217101be0ab806f004518be9ea815c8c2f0cc44d342958efe0ef496d839b054e0a546a389e6852b0e6c12282a7017602cc2ad82751dea0a540124609824a383a302c0cb0e9517fe2ac858d11623ecca9f45f98cf2459a2f5ce552745077e3fe844d0c4617442e7929680df077c03740b38496034c22e80b30141179625f905e852b035421d401385720ee41ce887720f2077414a8a79002614fc53345a38b42168c52f45e39d5e368c1008eca8bc344e455944738c9a11ca2eecf3901ed17363e38d1683ab075430a82328b7736bca598ee28b730a7414c85ef06fd07a68e381e88b6f0e542ac81668b53185c30e80348b3f0bf414d45839a1e432a2adc2a7048a0e6c91c4557a5660a6216cc4bb05b115565af8ab887032c3458b8b130aa60e022a5c60d274111b625e8c8e804320f40104327810e1cb2177cb4b20ca2c8216bcb471696482458242d3811a28da0f5d00103d507661cc857724623e0c2c5889107b50076169801d04aa0b5c177832703b215dc64a907519590c9e19381d986a60ecc1c5895d12ea0f1425d84bd020e219c0ec8cbc864f156464a84bb06a620ac2e58bc308da32ba177cb0f164e0e9c177891516790bbe1a984bb0aaa0e9c4159545158611b4aa442d785a6007412a82d707660bbc19383530a960e6c1c5895d12ea0f1425e810710ce21a47bf8f6b024a057404780ef13d2332a2a5c5590aee0e2c1e2905512ea219c43484a9097a041c7bf8fb31ed605a409280a302ba02340478ef9141e332a193c3b30aee0e743728d4f1356177c31f838b12ea23641e2810717aa21a41a98239064d0bbe1778577073a1b944d585df195e18fc48142d785ae2cf42ab8b0f248640b216bcb0f1a9e26ac561954905ae2cfa2a1cf7f0a5b14b40ae453d9c9e1dba169c25505da095400e805f05a50eb647a88ff1efe1fa40ba934126dd0c6632783970ab50b4e29e8b1505a62c2c25d8df113110b4e29e8b1508c615644998573096a14542c6867d157622bc458839b01760c644208fb323662a949b78d0915ee06fc0838031075a0a0c14282d3047e033458680af021637a229ec5590a7a2c2c1a984bb1056172c55d846d162d14f62ac89ab0a371d0c58b44f3817609ca229c559076615dc7c192310b16015406188b11f0e114a274c5b5050d134602f8254898f18a47974453914a166a00ec25500be007219fc0ab021e0592109d1af1909081e30584bd0d41017e82d84b523fd007612a801d05da2c3a00ec25500be0bb45898b1507320074003c007161500762b984b5003a2a1c4938abb154a18fc05d8db280bf0954176805e833f0e2c518405f84aa3a2c5898933161a15643a18b17137e2bdc02f8251067e2c2c25d858f115e22c445a88b308a63ecc41988cf0fca084c55294e90c1a) (q (ReplayFast.packedGroup 6 0xf6e7bf877502ee486c1ed41718ab2132c65b8c6302e22e0c1e7860d0b1a0cd464d88b3215e1f944ab433f976e2f244c3837a84b3004c08f834f011a0964090842b08060cfc1d493a30a86219a19fc3a9067e14b2215c2a9069e0ae40e8931b270652f401280d30496346a201c5590aee05641b0815d024a100c5af88f51efe05d41d78d8d18b9100e6c68cac86c322c40958f8716be32b40988c6282b32f1c5db852717850486154834f023e1bc445693db1a7a0484993917d0f9a0dcc15e82bb03520bf44f2815922790966046834f0026047c05f815d024a096219fcf7f10ce4bbc5ee8a7d177509660098e8b025615dc46841cf8b0a49c20b8c46d278a0f3c8ae412b8aee22bc4588f7f1f0e3dac0ba83af18c622945db4127874a2c1204ccc65075e04c47c1407d976e2efc22b8bc280772a2465b402b96be32ea009c0130076049c5658ac10ab2026403e8ac7157600ac5618d8d115e22ec44e887114fa278455c8a9d068a1822015c9bf00562ae41b08abe824f00ec00985590132049c0e7812b1571049e2ba803b00262b042ac8099073a1df45638e4b241222bc4598ab91eee1f941a2866f1e6e1adc0938ac301e62aea093c3b90d762a542a58a9c80e302349a54029978e2f2c5e183b70611004e2bb80990ab2162c45d8871002601f40e7802907161b52014c099002601f42ac803b0db5004e2bb855900260ea45114013807615dc2ac858b115e004c5e3954f05720d141dc93031795004e2bb85590b1622cc3f288af113a22c401d8099073a1df41de8bc1178e01c45e18741098a2edc15c8029068a19bc79b8609177e4e7c35b8b4d02ae18340f3874f05ca1c04009831e80e30264015803b177e12ec2ac89bf176e0ebc7c185770b1622bc7bf817711623ecc5e088b30fca22d4442888700e21c040938055067e261c0b88bbd011e03143ea87f100ee09620b8c60b1a1a0f7c3aa8335246a1154053847080e300ec2bb858b115e02640158bbf09761614937403b813200ec0b8807085471c745974171839e01f472a82dc80e300ec03885590132073c57b807d02e1069e1098b0a82e32c5c095c3b10bf100ee09580710ab202641ce877d02e21f3420181a705720d141dc866f1e6e0a8c863939f0dba10ac01d81dd1ae229e201dc2b9068a4e0c1dc831f14ca1c047f180250d1200ec7c68953156510ae1ce83450efa19bc15c939f218e0ee435d814311ae05720d3c71d160d05c609580710ab202642018171137e00a40d3914b1655069e0d38d8d0b1e12ec59341a7868a22bc45888bb113a3ecc43890a3164e2c9430489e1154d05c61ca8afd22962bec015856b0ae62bfc2c583d7098a22c445d836306ca432c0598fb3107621c42279553078e12d4051832929d20234154842b097e02440d38ed709160354718817088572bfc57c8f972615100e1d282dc825701c42ac80990256100c58b85750b1622bc458889d1f66428c5868b130aea0ee41a282b9073a1f3458587a10ad6195c85881dd063a244409291d9161d100e04c80710ab204ac58b8b1324122bda095cb0d1626084c585802b161e15cc6c688af11623eccaa984b50152029402e802915ed017644e84c512661c3ca71851100ba0ffc0958b090faa12fc04787f100ee37346858dcf0f6227e424c8dca842712ec35241cf86a60e743be866f0a2502162bb85591aba16341d481ce80e3090c03880850ab23f44653416d9a5a1dba042c09900e202141a985590aee162c4588fb32a7e041c4ce8513057a3f442bb858b11623ecc4578f7f0dca0d4c1ce864918ca168c2ef83af22f6195c7c18caf006a13ac092853c810b156403880851fa232e2042c5590aee162c4588fb3116a233c457889d00e202641ce87cd010a05b421582b9068a0ee49818649195e1e84304863f170a12d48a8416d8aee15642c588af1efe0ebc8bd8402810b15642bb858b11623ecca9f810711661f94281816d010a0e8c1db8c650d762a5479b8b850e021adc83640858aee15642c588b11f660e549188f8300aa021437f8a2c82db15642bb858b11623ecca9f9553014a02a44578f77075e44849188f83145a192402a80030fde12d4111852f192102fe1dc86ba80e3090c04c807d00e202fa03ec3bd0f8e0d4c372924d0b56173429a807d0f8502fe65185590aee162c4588fb32146324c0158029193e149c62d40718ab20ef42bb809900e21f1c1a986e5249a17349508535096a1f0c2c682fd1162176c7d9848f05e501c62ac85770b1622c47d988af1efe026410980712a1232ac014917b18c101c62ac88b11f6654fc08581072aa6029405490a311661f9445a8885115e22741de8577073a11ac1b283af0bfe131486580710a5204940b6826080e30d942bb83af0bfe1314865802913b612d40b68261025e01c43ea8419011e12fc3f880be8bff32540148c5c88d722bc7bf857702ea04940bb855911623ecca9f81072aa6029405480a3214622cc3f288b5119e221444e83bd073a100c3a08529096a11ac038452998b20d1479b90730c121adc380906d16f111ae047841900aa030401484bf13b603dc00182a90fde2dac03b860d1a1611ac34f4071824a041c1ce807118b20ae41a286090c5d01c609281070052315c8d3860b085e10cc27180712a4a1d5a201c8af1efe15dc0ba817700aa15644588fb32a7e) (ReplayFast.packedGroup 6 0x22c47c38fb327f62ebc4d98b5f0b6e554c618810b021e02947e88dab0b5612d41118419011e12fc7098dc70196451c03b42238aee162c4588fb327f612d461789b3184a11c415484991856088c60b81430609088e25a85770446162a24ccc250a0613144c183ff00ce305c79f848f869218b2238cc2f184a182c3148f43079703d476c411987160ac408c433f84860cfc2ac8013077e0f2c238891b15820f3c5924471a7f63ecc43488b108da2afc8738aca88db452c8ba93a288d72cac1098ac688cb15641e5845d8ab243542b98a22867f11742ac83cb0ab215cc2c588b1096a0cfa22ec55906fe0f5c22bc2ed04a90f5e0098ab70ae616747b7812b07ae2bcc45d8329074a16ac4388ae315e2278455082a90c5a3b7222ac403178210ee9fd8bae8807428c2db8c930222309a0d3c1a715750f2e1ce8f6e877f2adc8a58ae88763023c25f80f705520362111c22313590d9e2ac8ae52b060d9a1cec8b111763ecc43893fb20b22bf4560868721120f1c5548ad7067206ac5994381870e1be206ccbc116f6063c06c437f80261c7457a4367a7f62c3219fc5591f664fec5608873166d0aee55b902915e904e602a8138847b0d34a6683b9047a0092103c3ed09fa080e88b8048839f159c2a7845d0375071619c812a83830cbc38789c0825715648ac412197d602b489241198656071206dd3fb1f6622c429589d0817f0d248f2405d896a19e43d3402b876219e486240299312193431a40138ab200ac16380130382017401480bf003900ae06d805d00520b1c0158013003a15c40e089ab0b1622c445d8fb310e24224a8a40db858e01740148013003a15c40e0858b117621c4844851a80bb0b1c00981c100522aec1d3847b003900ae01582c7002601740148559003a070405fcd8d116222ec7c3887121122d7c58a402b858e004c02e80290ab200745648d8d11623e1c7cc86b7005201741638013159200745638d8d11623e1c92f863f07323ecc0b480a3116a2214015811f13122afc8b893d9157a0f7425e820280bb156402e802b27b618fc1638029002600742b881c10b1622c445a88bb1f66233c43890891626544c5859317040e2c2202ec2c700562db40148013003a140c15d8aba80570b1c009801d0ae207040148d29116222ec7c38871005601748448691162901765648553158100ae1638013003a00a469488bb10e222c441d8fb3115e15640e0839d005608e41ca90a32aa654fc84480a301520294083838116262c34585805d15ee0ae41a283bb1292431c35b818d02ae096c1ee863f017d01762b884b500b902fe7f6854d079500ae1638013003a15c40e08301157500a6163801300be0702009c01300524b1499481a9023e1bacaa0835322fa00ac095833f08560dfc0a481191e76187c95790310f9619a4117871f05fa18f2015d2c506a6047c5b68e8b133a0cfc1bf951c8053004c0148559005604840e78345085602fc06d8b471676194c59583bf2ab1036e00981cf017e10ac090802b0ab2036c014859d04b32cf412c8ab0839f048401580db0ab200a40e7836716062d1c1d2917686cf15641b38b0515fe1bdc2aa43678ab229f4437888b1b1a167459e41cf824200ac2ac80290026047c26581cf168e194c5958567278a38f42b98367163d073e090802b01b600a43e7840329d2073c7ae8b04839f00ac06d87cf0026132c090838b0052047c1d28a7d102a356c4348f87039e42bc7ae8b2c839f1adc37986df1f32073c5a54403869e0aa4975859d1609048601580db0ab2004c014811f15922b1c090842b017e2a7412c8ac2824315cc1c5855929ce2ae415d93cd130a132c43786b7215e222c6b28abe8057004c5b68e8b27b622b4378839d0ad21df408f812100550aee56194e7157215c48e940db8052004c55d80db0b3a2c5206dc55916262db47458af7161e1c3c6c681a71166048498b87e529d227045844029802615dc01483530dd64b1419f8151055210ac09281d506fe036c7b58f7f115e04ac0a481190ab23cec2c6861f09524a4a095c6eb023e3a2c53f86ef1e761f2c95740db8ab2004c01492c5067e10ac154932903520d4c08f80db02560aec2bb845486ff0aa41a9811f0dd645f406a81d320d20a641b98e0085774f6c4ce83730576462c21d412ba58a0cfc09285771d1612d4095858c81b7004c01492c5067e04942158465176d02fe05f80da867f0234912431591ea23fc7bf87e908050bd66568cb70a4e318a12cc9e120a23632014c243005100ae3e683bd09fa13ec20985d90a7e152426694fd05ea0bf43e285b3062a199c40280b31152035471840298aee15646de801304b20cfc1bf82b916da0d141dc80290f9e047c45788b126063e1c01593cb16be1f3c65b8b83237e183425a8712805315643e7811f169a2f1c014860d27963d521bfc33f0aee05642ac837f08ab0d842c5437f80260cfc0ac82590aee36f445a88cf11623ecc4578f7f27b618fc2bb84d9058e0e54851816902ce02a4052837f075e2dac6308c5922a24c5c25e8c5686ff05dc0ba805501f2044c3ff87d113b604c4506433f84b2004c06d8243067d0a7e43388691f660f6a06dc4d3023e0ae41a283b92706050c54a873d258e057439a86f301ca021c07780db06fe00d4012829f0c72028219fc0131d1609642bb811f067e16740b8440382ea)))) (q (q (ReplayFast.packedGroup 6 0x4c0b88987175e282476180a3020e04545e48fb906f62f1c08e8bb6822b319c5de84b500262ebc2b383bd0aee0c0c0c98bc702b22f0c305811507fe10bc12b83dd169a0cec4e087570e021adc9ec90c309fe197417e927282e301442ac805d0aee162c4588f87109a3ecc151810b002616dcaa98b5f0152029408384b500e6289461882b3195a132c8048037215e05c46318cb70d6e094a159c5590aee162c4588fb30b6e3e1c5af801300e630c40848a25020e554c0518c67191e12d405280a908c622d444284d90a060ffc1308361023a32dc102860b040707b41068432823b02cc39481ab047a021c1f88203023901ce2ac85770b1622c47d985b7020e554c0518c67096a02941ca88b5119e2214419884d115e3dfc181819307ae0f946448a0d1956182c2068c5d022a095c5be818f22a20cec104869f0c9619140398675056510362ac85770b1622c47d985b70212554c05280a911661f9445a88cf075e26b41978d7d00aa3a343aa89c30fba1b1c35e870d24d62184322869887cb15642bb858b11623ecc2db81090606041caa980a318ce02940548463115e3dfc26c840d022a095c102c5590aee162c4588fb30b6e0424aa980a5015222cc3f288b5119e221441983e504c208144fd8b770faa063c306833b0fe201dc104420587fe182c2178433086a063c19d83cb02fe081221ac96904190f966468a1d17020ffc30786a1085e10cc325807307ca270c43d440d8aee162c4578f7f22f622cc3f288b5119e22144198c6118ae469c4ed860b085e10cc1e5820d04c3032c097826087af064c1818c670ace15dc6128c2b185e12f41ff917b0c16305c217811507ba095c5ae91510d3e18fc3368d07091a4f642a086a880a3156402e85770b1622c47d982a300a23f44324405182160a8c02e85590aee162c02888b10ab23e1c3768b5f0db501462ac86db0026156411180b308c615dc2c588b5110a22c47d988af09b216dcaa981070062028c052810901021f347e88a2d197212d46338c9100a2182c65787911c323d2c1ee8fef019603d421a94d30419014625a8cb90aee162c45987e5116a233c4428833115e214c79e8305192228b465c860b07fe10cc21783cb170a08340e880511d4d02067bb8f7f0dc63e7c08e90af099e0094040837d060a00ac8bd8cae86fb0d3409f815c860b3f44632424d811e0aa468d81d10692489c12694ff0b51095e1de82a90609069e801844880bb0a8c08581a700ba2b4409cc5590e862c5c55d80130ae612d43688f6f06fa19f458a88b1116a18fc1818fb3119e2c4caa9869f0146095c3058e79097e2c2202ecabb0426004c57285590b3a2c5402e84b51ede22c445a88b31f6620cc44288cf0fca16dcaa98107021a028c09c8c67161104e60c98b0f0b562c4c49984d907fe182c0e0842f15ee0f2c08a83d71549017655d859d162a02cc2ac91f90b1622bc4588f771f66554c0528b1704f64d9c02e8af70e02100c58987cd0e0e2c3c0a18e1902723932201c23d0dc604721ebc2a9091d0f2e0c7915106761a7c2e082050c8a1d542f383e50e0621e208bc08f097e0f9c222877f099616149e283b1081a045c0e7c161039d0f26394823c806f132c01b43b1811e0f9c25f93c5088a10340c3438fa2960bb456a438185da2ad21b3c3811edd0b761768adc859f490c9d142a3859e0a8c1218013077e0e1c16e8abf156a12ec1d3909885bb452c87782dc85470b3c085855906ce156400983bf05462afc25d858f116222ec7d98f8710e2428482c8ac915721c74815853306df558456342a380260efc8a582a322960e1c2b990530b3a04ac8b08b2d067214cc23542cf82160dbc167810b0e3a115c1c38c3711760e044388a8115690e0645888bb1f0e21c45af908922fe0f1c56f833906062b72167c10b059e0dbe2ac836789b215dc2c588bb10e222c47d983a91f0647ec520838100aa004c4c08f6d2a5a00c407c8113012a200a167c10b096a15642c782cf01660d9c1b788bb10e241644588f871f662d7c3438873078e0ce41c4837f1eda54b458f81070146319a1c4c5eb15662c8c89d8b48859f12c42ac858f01660dbc2b982ce86df22ec43888b100262adc82c880115722b2c1b783c9158d0dbe7c38fb30ace0c0c3948ac9047a38f41f88430859f163c45d8871116220ec7d983891bfe4e8ca9c83c706c60e9419483670d0e0ce47b682cf27c218fc1b7837f168e2c0c557918f02290dfe1818b0503562ac21b7c6d516962acc5a48d1b06de41321b3c3d706fd0cfe1d980cf096235f216dd05b17dd042e085833f0ab20d9c16d8b0c86cf004c1b385591c760a7216dca6917d90a76534825482170cfc085829d161a2f045b08c92853b1564009829d10263ecc44488b105b615dc6de42db95762c2c056912884a70e3c158832f135a094c16d43058692258214ec4030875088e7e88c32821f1564ac18c8682170cfc2ac801306ce15dc2c588b11f66042c6148a09014612d41d8833f0216004c2ac83670aee162c4588fb3185228247618109178202a47e88dab096a3e1c5af8ca50b56328c05280a3190e182c08781ed011a0aa41118c5b03a2489c1a48f290539088e50285770b1622cc3f288b5110a22bc7bf832f22f626b43aa8c9f024a18c438089170a3d043e61480d90c520f2a085c33f0ab2004c1b385770b16) (ReplayFast.packedGroup 6 0x428c06980d502e231641519009004a325404383e513220d241034081984e02b45d7407380e6020402b80270ae6156402880c1002602a405f80a5096a35f42c680c3075e0ecc4588bc9176e2e8c7c38fb90546034c06a8bc7005e061c08e40c3804e01cc00980a9017e029404080570ae6156402880c11afa14541d780c318c640241598cac817f156471d40a9975e167461840a5994a16745e04073896a15ac0408057004e15cc2ac80510182004c6be858d0fda0e8c1ac83af076622c40928fb302d2059c051810700e612fc633807d0b5602a40528bae815312fc04793fb18b6036415481d10692489ca7f81c30c3a167a052c55900a203046be8359004e15cc2c688b11f6605a4052816700621fb407c80a3116a233c4578ffb024a0ebc1b28013136630a460b8c2f015237b461540a98ab2004c13089f90fba113c414848709160f747f7863f02ae39d48a884d480fb09549fd8bec80e7015c2ac8051018235f41ac80270ae616344588fb302ce041c0b480a311661f9445a8885115e3dfc1d98081002601cc5d78ba327f604545e0407380ae156402880c11afa0d6401385730b1a22c47d98167020e05a405188b5119e22144578f7f0102004c0548303017e01cc03e40bf87ae0a72054c0570ab201440608d7d06b2009c2b9858d11623ecc0b480a30fda04941d983af0102004c64380a927f62fb462d85ab01c2036404682a903a20d242e380be815316344578ffb01821fb40928d7d075e0a7460b80d501c237b4615841100b9020602b8081004e15cc2ac805101821bb425a85151afa0edc5e54081896a015c01385730ab2014406080131afa16343f683b7075e0ecc45788b1024a2f2c6328bf71f66034c06a95531b56061c05181290102319c01287cd010e0fc43c88559018235f41db8c9107662fdc06a841101c2330a02bc0270ae6156402880c100262b944998abb096a1b441e7858d162a2c2c45788b1116a22cc7bb8ffb113a3ecc4198885119e1f946dd95530b6e4fec05180a9014a041c084813918ce2b4458480d301aa04ac58b830303262c4c587860b07fe223c21784330a620f2c02b850e825719e49b3805b15ee2c3c15184cb0375009e1c5805101822514013805100260efc095838100a2009c00983bf071e04ae2ac80c104f6034c06a8f6f115e22c445d8ffb1f663e1c4388f6d2a5a4fec82c810d021204ac55f891d15822ae48508e3705ce029c40082a3159219b456580250a663f140438ac715860ce44f08405153a072c106834903a2365a095c5591ede22ec438905911623ecc851868715f62a9c095846d035635b2109c213078d0a8e09d812884273ecc9f893fb1669009e02880270702009c22b82130f4a0a8c23242bb878e0f1419c90ec854715641b342138ab2435416741c595ea357c12a40278ab2004c06980d5004e2adc25a88011ede2b2c45888bb073a3ecc43881872a5a41640518ab9023a0dba013c559248615647b7801301a6009c0e2821301aa1564458839d1f66061ca9680a318ce1a1c82c812b06520ce45818aaf011a0aa40e88f5b1b3a1ce449a42138ab2490c00981c520b21a1c2ac859d1ede0dfc1ce41c5871615642ce812b0ae612d4579832920aa16ac1d28af115c60cf417b8aa0804f004c15d8027038a12d410941c5838a2d22013c57300260aec2ac89990e8a156434393a3199a17ac1e383ab1f664fc41c48ab327f62d2c04682a9166e489c013840284af02344324253942223ca08cc3a50231084e2ac8872840b326c76a8bf484072fd419f8c8e838f192449f8c9c82b3284c5f4410b97ee0cfc648407791e62ba202ec4b1082d014603b805100ba0a8c0858bbf12822e8a085c577079e145c5f540c38a2e2fd203bc46300a2017415180770aee15642c588b11f66004c4c38baf1746282476183b3006248c47c180c3038d01de02e85770ab2162c4588fb30216014415185b72aa6041c0518c6700ee15dc2ac858b11623e1c5af829d00fa0c0c02f8bf480fb15dc2ac858b115e3dfc23184d900fa056416d900900be12d44cf8be917c6182c206415980be01f42bb85590b1622c47d985b7021212d4aa980a5006222d4442899f17d2182c1308203040901f602f8bf280ef01746ba80510546017c5fb405182b201442ac805d0aee162c4588fb30546042c0098077177e2ebc25d897b1d862f2408385690426542403e9009178615642bb858b11623ecc0098baf1412029c7618109021a12ec4c388b30fca22d446788af1efe09844e1824d169a083404682a904ae36ba126c60d06761d543ab870b24d6271c321869880fb004c5d78bbf0aee162c45987e511623ecc03e954d0996161419789ad09f604941294213a16614cc03e40778ab215dc2c588b30fca22c47c38fb3115e3dfc26c82130b6e2d7c6138107193615a40b88c9906c231648048c95042615642bb858b115e3dfc4588f8716be326c0b88c991f6616dc0848a012aa6029405488b5106612d413087d50fe20f9420c824d00ee2de40c7860d067608221f2c55904c2084c64c85770b1622c47d985b702122804aa980a5015222d44428c85040a182c101c3ff04050d861d7917b065e05d464a81250996161478b425392de14720b8d0b30a6632548bd8c5882b301442ac805d0aee162c45987e5116a22144588f871f6622bc7bf82a30216)) (q (ReplayFast.packedGroup 6 0x18469488b5119e19f449740f38252060c12180f304aa26cc2298c3081e715640794183830622c47c381c115ca3ee458a41c1917621c406c8255205a2bca094c1290382090c01d84bd0c16156419f85590aee162c45987e511623ecc4578f7f17c635ac03e8527135a1d5416d81250e02161484841c18252004c1cf8559030622c445988bb1f661f9443881c315ca36ec57b860b065e07043ab8b0f0d6e132c4048044838729f40ab8ae2830715641f0415787160aea094c03b0ab204a4121829d0962156419f85590aee162c4588fb31d8604245048031014622cc3f288b5110a22bc7fd8f7f0026267c03e860b20120b6c1ff8261085e10cc1ee812b17d619844048fed0d6e113c4f184a3012a0832095c109006222cc3f288b5119e029c4e1824d041904a601d855902522b444998ae501b612f43058b0d0b1e402445788b1116a2c3c7fd8fb3110a233c33e83ff14123b0c7dd805b086600c408480c7019a0832094c38b025209541d384bd213104a619c84b12a6d03ce2bb858b11623e1c7dc820281b322ec43888b11f0e3ee406c95328077004c07982a700761f340948c9119ae2c8c1d4812b011a022c37d833318dd04ae66b8629237e2e32094c03b0ab23f442ac8801161103ce01d80f319220bb45ff40f3807615d40798bfb09de3232079c03b1fca1f342ac801301e60c241598129090204ac4fd8c2503be323a095c57507161a3c46c8bfc82533f942ac8309056615d409483910256172c46c90be82572fa419c885681e71f3401d8013025612041e7403b81e6156401d8cb916920e2c1d484bd0b2500ee3e680f30026055c2ac82c5097a182c17b858f115e22c445988bb1efe3ecc3f288710076070c53e89ad22f63a345168caf0d6e060c1bd8cba83070914153839f14ae354464e879f0ad236ac653818307be131a0e1c55918ca0ea4a968f6d13c254cc051810716ea3f04611403b82ae004c15380f3097a0bdc2c788bb10e222c47c388af0c161f3441782c50116070c314803b1af20efc7d18c3285ef004c58b858f117621c44f08a7d1566022c58342d78aea156449e40f38aea156407984bd0b1a22bc7bb9191038b15644008b1281e715d40098157054e156425e860b0b0e22bc45888bb1eee3e1c43880f3007646442ac82d7002503ce2ac85750b0e22ec43888af1eee35643e68013038646442ac8af7288e1a2469580f315c6256c0c194e8838709141538a570116100a022c56909f6011427b4157838a055c65c84bd0819055e0e2815703862fdc65d8a2d08a62c5a0e1c5590716070c37c838e838743542ac833906e243342bb81c2838b055c2ac81c505ee41945f942f78aea15641c58381071212c41e641c58ab20e8c2ac85750b1622ec43888b11f0e511c7dc8dd117e9055e3e680130902071417b8157197210364ae8b4882af004c3e68481038a0bdc1cf858f116222d445d8fb3119e21c42028c9d29be18fc7fc879d0ad21adc6d58ca700e600741ef8156880b0e2c86a83c4880713041f2c6291e99071600987cd090215640e283d707ca172c12a43e58aea15641c88fd107010f5e25b90f487032c4c46c8adc838b15d42ac858b115e22c47d981c5004e3e0c918838107471d0c12a43819eee35348e085750eee15641c880db14123b0c90d803102120e8a0e2c5750b1622ec43888af1eee0f5c1c080f3003a07121ebc74315a10f3e584868f16410e3e57a838f0ae20aca1e6c3910ab21662042c013048a519480c836b1fa632dc640838b01090f2e5a392f915e10efe2ac8a7d090a320c1ec8c5487632d2c97c8af485af0b5c58a92f915c90b5e07995790d1e2cf43808af3152a0b5a1d1c49d0196031442487e10a121a9c264403b9f7200ec65d8d89169500ee0098559288e00ec80c8b14873b32742558ca6871f2c5c5a590d514550e26832825487034354a99403ba88e00ea1bfd1cd19390dc6a998f9d239d083e1a78023041d0dbe25b904f07be2a3a1b3c70f088623ca04ec77f054e0ef417392db013a44fc32f85bf1a8e3e821b2c4bd173d0d863bf858509963fcc09e8141039f073c0dd411d8c2604721acc5d50b710b662b082d885070e9c141405b8af2016a188c3a91cad0bde25d8cc0801f002c00742ef869e1382013c3a9004d0b9e05b855a80c30b1c03041e186e20782167c25517c10b16128801285670b1c00e410382060b1205ac0b50621024e2fb8d8a801f003c04942078afe17a2008c7810021077e89883cc8397023c1f383b1088a3de422641c7897e0f9c0ef41c385de2b7a0e0c4bd0ae2465c0e04193a27e4eaa0b8c7fd0c4611320aac0630a3d04e6808952682572c645918eab15a504a661a82551d5630fa090c5771fce162a08ec72b02a9026604c8cae822b15c483d40d9874e2b7a061c4ad165902b645a8885115e2274a7192ed085d02a666c88d2814b30bc6158527182d020665280db196d01ce65380db1971015e61983b7246101465728b0d28ae2c52013c3b707662fda009c559004e014406080130ae6015c03984b51afa16343f68365076e0ebc45788b1038e3fec7d98455014a428c040915c814b2efc5db84511c6e40243ed850717850206009802700e6015c2ac8051018212d46be83590ae616344588fb302d2020422a84d902ce041c0518887115e3dfc1db81c70fda04941d983af0242) (q (ReplayFast.packedGroup 6 0x17e01d801d04aa004c0478559073e115c5728573096a0acc33e8f6f116222d402f8fb3112e233c5868fbb098a2a941a791491d7a26f430186b709021a6427281e71615017e009931716da05f45858af7154a53a43068366803b018402f803b00c2036c2bb808f003a024c0798bf517da25ec1a58bea803b018406d801d04862fb200ec013055600ec00e8061058e023c2ac81c7022a090c25a8bef1ede40244588be306ae3ecc4d685951d8504561c885591b1a048437c88b1116a22cc4cf8b55096a2fac7d988330fca0984306833b13c6282409582d5041103ce009839f0076007403080db07220b1c04785590126267c5f68f6f0ad222c47d9884d14123b0c05181071a8e319c5f580d917de132c80485c909f62f8c6b584610d6e44d4a3840d98ab23dbc4588fb314123b0c25a82610256369a049c3a901e5018600e803b011e10642ac801301b6036408a82ed161e12d44998573161a161408b90090cfa3dbc585806115ee22bc45888b50bf611441cf832f1ff63ecc46780cd018e12845048ec31f760ff405180ab02122a948a2827900f60aac0a980931b6d036606d8391003a00ec04785590ae2363445788b11ff63ecc5048ec30146041c09b80d9096a24cc586867d18ce2c2c2fd8451019a12840958ddb1baa160c3d885051bb104de2ac8d8d117621c40ab8ad0822b1564568924302ad043e82787eb104503661d3811480c3018458a8b0b11ba3ee2030c3a701b247744798b2c80ab2b648048ad6803b156400982c50f9a007402a825500c20acc11185770ab20e2c50989d511820a1c25d8c550902311a030c5591b1a22ec4388405021d015600e80270ab2018402a8137033f29a45fb4137803a009c0308055004e156404ac4b520861a0426d405587220b1c2bb803b011e156400982c51b120ce40e180f310de43e4aa580950556222c092805512ea041c086810902ba0d5c17c8137100e1fe46b280ae80c300740138559053a043a00ec20d04aa067c00e806121aa0ed458b419f95ca067c57a4061841a156423d8060853b0e442ac8114841b083486a8b17076a2b42106c559041a15cc25a858d115e3ddc58b87ad0d022b42106c559248654ca087c027061248c40678bf681e70ce437d407195e61a3c57a406184aa2c5c57283b506120aca01dc559002600ec03080f300e22c7c2b9810f19aa0e647b7875f197e0a5461d8a111919043e00980f300c201c458f803b077a09141538559073e273404e8c6b096a0ebc4d68d7d024a0834664407180c203cc01d810f00e104a67e98ccc80e30a7400982a70ab201c41218c8f184a3dbc1cd896c80e30a742ac8071191e38b47dc407181b60e4400983bd048a0a9c2ac83a90672070c09486fb018201c2087c03b00c203cc14e8577002609141538559073e273404e8a571aa212d42c688b111763ecc43885590a42545c0878c2518ae3b0c29381070f22322214ec013054e15647b788b111763e1c438829d16423ee47e9839b15cd0a764e68af914fa2c220e1c57707523e52079c0610ab203cc0e18a6917f5070e0798559053a03cc030855914d215645f492431b1104a64778115198a402466540f380c22c241768ad280c303cc09482c50386018449c824d0ab2287465b8c61097a3dbc4d686051af9018609480f3038609340098061007615cc1de8245054e15641cf809d14ae0f5c26083d31afa22c40608fb323260a6434282bb014654b45048c2e8577091415385dd04dd070e079801300c200ec0948573054e20bc4e6808b0f9e408403381c3097a25741ec8c2e838718a43e78559097a163415d8b811956183c0e142bb917621c41d48a1113162e72126c3af075231820c1c7b11b5903ce01d801300c204a42588573054e15642c688b101e62bc404e83ca81e700ec0308129002615cc2ac84b10b1a22ec4388b13054e250c82c8b331606273404580f320121f3c3148b4f07fe019c7a04129825200ec03083bd002620bc16281830f9e093415d84bd0c160b4c16e829525b613042eb83e485bb30c44d9837b182d0b4e2ac85770b1622ec4388013058a121453e89e118422dcc96d85d6857701840c187cf00260a9c04586290c163b8a126c03b00c204a40c187cf0ab215dc2c588bb10e222cc3f288b11f0e0ef40098fb91b12182c1268c6305ea0cbc2c291df0ea90936153808b204218a40338cad03870ffc7a041838076018409485590aee162c45d8871077a004c12282a7073e273404e8a57096213040c181c3075e29f44d69231014a0494106c0c11cc6151c8c982992022148a0e1c5590aee162c45d887111623ecc60b91fb13c254b406082d316b5060e009839f048a0a9c52b84c1096215642bb858b116a233c4588fb31412028c90a826f0c7e182c34c866d0eca40ec7a1412980260184153818302521f3c0e184bd03be163c45888bb1fa621c41cd8ae514fa2b8a0efcb1506162c120e1c2a7011618a45a78ee28253018401d8013013a04a20c1c03b00c20b1c0948183087e07061c88559162a2c1419c895e83071f3c0098559011640842b984bd0b0e22c47c38fb904b22c52094c03b0026018412282a7139a295c25884c10c1604a46b48aab0c423d0a094c62906ae53a477f4061825201842ac8183067e2fca0c1c93902530184589806105b903ce59d90091665018607982c7003a) (ReplayFast.packedGroup 6 0xa5412f8b6f0ebe2dca02fc03b011e001c009801d054e0ea437d833301260e2c2bb805f135e308403c875f183a0d2c60d40718076023c0038013003a0a9c1d486fb067a0ca404980030aee022c0b583410e2a2d9a030ccbb20ea3272008c01300ee0e6c001801100c20074153855900e204a465d40778006004403080070aee00ec2ac83050a4e01c46198cbb1b2a32bc1c8875f1c2a3272038c0070ab200440018061060a0ebc384951880c3001c009801d054e00ec04783a901261bec199833d00c2097c5b983d116e90186610868f1845004600180070026007412282a70076023c1dc808b02d6004425a85770ab2163416b88b118663f2465d405787720914153808f0546055c08a40118752024c37d833d16d21a3c5b34003800e004c00e82450ab20e7c00883bd013a273400184b500ae305c05283af135a1614731854702f635f202bc0070ab215dc00e801300220a9c1228a57000612d42c688b5119e22c4443884d1f6622bc42989cd013a0ef41cf839101b6282476180a3020e351c137921513ce063431f82af0206015c1d7832f235a35f40609193053219b40de87470d31015e62c8c5b22e615a41ee84f88007004c00e8011139a00ec153809d077a1e941228a57073e001c2bb808f083215641d480930df60ccc19e89af1836109c7b784b508a22aac45788b1116a53c47bf8ffb1f66221c46780c1019603147b5952d1eda464c05180ab01f219b417e8d47242a000c03d84a10d4651a44f3863f10ea1fd4a5d910122e61a641f18de08023004c00e801100ae018412f87cd26ee001c2bb803b0ab201c425a858d115e3ddc1828527135a44846578125170a3f6c1af407180260074153801100ae018412f80070076023c1d486fb00e20ccc19e8b7480e7006c10740719aea001a030c00700260074153803b011e156411183a90df60ccc7e88c2280af00440038013003a15640f88001018247ec02b40118026007415380070076023c2ac809300223f4403940118076023c009801d054e001c0498245073e15a43e68ff90f3e196435b847900220e442bb8559096a16344588fb3109a05a4051826f031a46b41824011848a0a9c04783b9011600040ee901d01c23f0c14d4007802600741538559000e004403082c707963332030c00700222d1c2b98b13071600ec578945716660d2c3af8b2a8023001c009801d00222c4c2ac809d139a2bc47b78a21160500460038b49038a001e009801d002201845728071162a0e6403b8295000d01de009801d00c201c458a801115ca0e6c15387c9162e01dc57b91211fa6241a03bc2a71a960f62038c013003a00440308ae5013a07c48fc8b1715ee4484486888b1c1a392c58640618022004c00e82a7071603cc03b807100c20e6c14a816b025629f44348fd30186077a095cafd160a29dc57d407180ee0044009801d054e01c41cd812b02d70a9c7a240778022004c00e8245054e295c0be89cd013a01dc0b58ae282fb0e2c0088013003a043c72a85590ae604dc19990cc826f2004583410f83e23dcc57a40f38022004c00e8245054e00ec04780f3026e1dfc1de810f02fa0b9c08f92db227e175c8c9829927561c640ae8fc301d60b7a0becaf315c60d2c53e905100ed043e09b8013054e15640459009021e2bb45798d8d11623ecc7c3925b1eda3e649fa9260826f004c15380710736043c095c12b14fa2c1c3478b048257219c4348f771fa60ec48908b04821f0b9c15382a3227e435c1ec40f389b20044009801d048a0a9c2ac8a5701e6027403b813715d103ce3e688ad1bdd004616380f3002201440798011162a3ee447f888b00760d2c4798b0a802303cc1638013003a09141538559073e295c585812b139a12d42b98af7065e0ac40878b0d0ad200446b288b11f6601342a4941513cd00464e683bd073e09140f08ff90f3e279c008865f0d5e39243b2412b81e604ac06d8b0c8257004c00e80f3162e47e412282a714ae2c2c1cf803b011e15a43e68ff90cbe196423c8d65115e3ddc8908af70772022c0ee8aa5053641bc2dd40f3803a156419c80db025603cc3e7817d03822cd454c8afc8383007409580f30f9e05f4009803b03ce07040ec8091854e023c05d80b3038e072c04841e7803a04ac07987cf02fa00ec25f81c103b345848ee8b2c8383007409580f30f9e05f41c885730ebe07020e1d4bf0d0617b20bec0130ab2022c81089dd04b103ce09580db0026007401d808f02fa070c04581c701e5045607b829903b6038a079c5590ae612d4079858d22ea045459641c3872239548ee8b4b102a2c120becb370d1e2cd20abc0d501a6023c0c382a3227e0fb490184fd089a050c90886d31aad04ae009801d048a0a9c2ac8a570256273425a81570ae64584546415781b623cc09bc01d002612d44e6839f0ab222c445d8fb3110e21c4a968f6d14fa2784051810715fa2a8c90a84511ad218fc32c846f007a24da095c013003a09141538a570ab203cc090c801165d03ce2b98d65115e22ec7fd8871288e54cc4f08e55054a2aca00ec0f30ab229a4079801d04862fca079c01d01e60bb45894115872222c47c888ba81e7007456e405f8ab2149c0ec8c20803b0074268801d04aa004c2ac805f0556115c187405f803a00ec02f84570ae612d458a89271c3e1934586834b161501865798d6715d5))))) (q (q (q (ReplayFast.packedGroup 6 0x1ff436b8626800b004c00082a70556000c00284b515a22c2c33e801111922c52008cb0b08a22a942b98ad1096a004c1cf8011162e051453887c715ca2c349dd804d0222007402a8af7161e0cb40df872720e2426c74e8e27117e053c2de40119d562b42002c01300020a9c0088004800315640098041048a011c25a8573000202ec52b8b150b1a249c458863f1f66438403c8dba8003011c2b98b0b00be011c0098041161615cc25a80030ab206bc58b86790b1a31b44578af71ff6446400040478082011c03d8013048a295c03b8463010212fc25a8ece810315cc3ba80130ab20b1425a858d116222d47d98f871fa62214a968f6d1f32497c1cd80310b8a11a40408aeb124a1afc26f84e30c82432c22c80af0fee22f43038401085d020645d8871042622c203dc013048a295c03b8559096a379c03cc567016602ec7d98f871fa6496c71e826d099e10c41ad9069204d01de009855910023dbc5a588bb052a21c403d8af2808f004c0208003008e01dc1c585590ae63dbc4588fd3073601e4a2b82d915d101e63af8b2480ef156403b8ccd0f0a004c1228fb31f0e3f4c92d8f6d1f3209ac13681070d6e13f4aa083eb06b60d5430f92af0ede1f2c11787b10c7901de2ac8ccd00263ecc7c3925b00a23db2023c38b00260914001855900ee023c0238079166a200432a8b4b020e04443bf83bd15e60b9c149835304be4b6c0c9815c80f3000c00981af071615647b78079115e22c445d8f771f6621c49fd810f1caa04dc1e183310bc2097c6f7404780ee0e2c00980030ab2011c7b788010caa22c445d8b4b020e3ecc438877f077a54b4051807b15e60e6c1738e011252438496d913f0b7d01ee0099059160a022c3438ab0808f000c009839f209a18fc2b48cfd0dc606bc04782450ab23dbc45888bb1f66221c438952d1eda028c083826f09fa13ec02383dd099e133489f89e5000203dc1b981370952380482c917315d101de00980030ab212d403b807b165a2c8459a85731ede0dbc4a188b10c7e2bcc7d9952f21c101ee009839f0ab212d400181af0ae616344588fb32a5a028c90a863f1eda22bc7bb838b00f204440878d2106de048203cc801166d01de25a84c1002609142ac807700e215cc083957680ef20045a580770e4e161480784cb1b5901de590806700ba2cf2038c39f0dc6354427e40519f323ef49304041800615640098007007a12d45688573008202ec54b8b1500ee2c242c6834b116201c4028407780262a5c58a803b161a0d948278ae5116201c61a990928077004c54b8b150cfa15641b08567161e0ffc2c39571115e22c445a86b71ff63e1c46784a124be10dc22785310c7e2a94246835500750106003803d0ae62c2c020805fa0ea2c52020c007007a2c2c2288573096a000c009839f0f8e29c49dd8b0d009a015458787272136087c98388bf008216f408e813d209101562ac84c50b0e35cc864404d961a2c2c2608b0907e652da01ec5730602004c00880bb0006156412a84b50b1a22c445d8fb31f0e21c47b693fb20b2041c56b8acf0ace319c181834d00aa2b4c56f83ff1c7a3e6426184310d6e00ee1ee80ac802315cc1c580030ab2004c17f8010803b1f1c3948e730a76184c52c40118ab2095425a8ad50b1a25ec4588adf1f660e7c9fd8a7115ad001e2ac8005096a2b442e58b16800b1564176845a8007000c0038013003a0a9c01d808f000a004405d84bf052a024407b80c1009900460088003000e15dc009801d054e156425a858d116200f41cd8fd312ba32da01ec003000e001425a805f049a00442bb8013003a0a9c01d808f007a3264617897b00ed00f62ac8577096a16344588f87007a310c51c8c5280bf004400180070aee0074009816b00be3264617897b196d017e4ae8006800b000c0038013003a0a9c01d808f0ab2001405d84bf012203dc060804d02d60934918404d8ab247ec61780bf1945001600382430022000c0038577002600741538c99196e32e400288f3010a22c201ec6fb065631cc1298c808023004c00e8245054e295c00180070aee00ec04785590022093403883bd013a12d42c68d7d115e22c445d80c11efe3ecc4438871232605d43418685024a00f4026805f185d01369fd8c7720b2328a01ec39f048a15a423c803d0f4618fc32f91f513ca0f74266804d22e6310a038c0110006001c12685770ab212d42c688af1eee01c48ab8cb880e3001c4578f7f0aee05d409288b11f66004c00e82a70076023c02fc6fb1eda0ca49ab40118026007412282a70006001c2ac89cd0772000425a80c105ae53c465c4003800e15dc009801d054e00ec2ac800300221dfc1de805f00e201e41cd82e704be4b6c25a913f03d2163445888b31fa61f9463182f517064c1c19a860d0ca101e600187cf00e2017c0088007007601dc03c84bf124619ac6b184b51ea501e62bb8559096a16344588f871f72497c3268c2680ef1f3c00e83bd000e15dc01d855918c630c417a80811ede12d42c294c5022e22bc4d6866d19363fec092845124024512038c05f003a004c0088003000e0a9c01d808f02d61f3c8108071097e02443358d631dd901c62bb84b500e230c488a8c2680e315642bb84b50b1a22c47c38fb91936289406c8cac80bf004400180070aee004c00e82a70076023c1c583a90df60ccc19e807100be) (ReplayFast.packedGroup 6 0x219c434859b1efe0314924409b80024b042b29177026501de000800d0012024c03b8c4f19de33dc1c383ab0af62d0c46c80a518260d341718289066e219c5cc93a301162f6203bc001012601dc056809b18a102b600094d928a602ac8ab800105e233c203bc001071a00345c88001069a00243e580a9000253642b2945322ee02ac056808b00ee3aea056c00122ae2f6a055c00122ae2d12054c00128965132052c001189e017c4e58c7c813700046258aef26b2307a03bc00127e20cdc40d8b510682030403b40998b6a452c6224095a63e1a6a049c00100f600343e78edc810b023c3144081875215941c59517053e43e203ec00119e501ee000800880ef16049224071847601c47a184291e4901c6216953080df0004335822480cf00043588cb1185a0cec5bf40618002322c61c8339199d017e000945a80bb00043b9405780022fc40d98b1080ab15748bb4051a5065074183404d866e2ab2023c00118be32c44958b10808b030407089bb094901060609244807b0ea4093402b8bea0c8a014c391058e06349fa91d500250076393877080274fcc76140078a164054164400586462174190830d06da0de480d8270800712fc4d84001896a0004003801d0026000c00282a70052091452b80bb007a12fc04780f7018200ac14a80410aee15642c687ed116204947d9925b1fa64dbc136810721be05741aa93f48083329405f8c30805712d4015403d8026001412282a70052295c00180b3003a001c00085770ab20b1425a858d11623ecc7c3802b052a00f492d8fd31f3211f41b6826d0d6e10c46838041008a250c16e40458aee15642c688b11f0e3e647d9936f07321dd44578a051852316c16683af135a04b442f8d7d0136166a020c34d0e5208f435a81b1031500ae2bb85590b1a22c4376802b25f23652015c2450aee15642c682d71eea22c2014c01d002600141538007000215dc0018559096a163445788b11efe3e1c0158041005201140098ca5017e30c414983530d92541a014c041000e00042bb802900c10106001802b011e00042bb8559000e12d42c688b11f6600740098005048a0a9c1cf81af005236ac173829306a60c1404c89ad0fb2134c092913f02ba041c0b280a31dea485469d8a3b081601ba015c0010aee156400384b50b1a22c47c3801d002600141538003005606bc02080459fa60e6c4c48a8a808315642c688b1110e329464d8c8f12860f7c455836f25ee30c2015c0010aee156400384b50b1a22c44438fb3003a004c00282a700523244653839d193a36ac97b836e805300042bb8559000e12d42c688af1eee004c0148004803b000c009801d005600ee05d80108057007404780030026001412282a7000e00042bb855900561e1425a858d11623ecc7c38fd324b64dbc7cc836b073609b408386b705ae550427e806107d64fd41aa861f2846082c3b782970c7a08ba015c01d000a001c00085770006156400984b50b1a22bc4588f7f1f6600ac3768fd1008200eca834041811e0a9c1a682930e5230c402b8ec3020e0574070919306261a0c168940d02d900ae00085770ab2001c25a858d1162221c7d980050006004c1cf81af209a1b8c31f802b193a45cc1ee842109fa253c619402b8006004c00281af000215dc2ac858d115e3ddc0038029a03200ac182401d8026001415380010aee156400e802900f223a2014c013000a0914153801d14ae000c00380010ab2323c376836100ce4c2c656401d802600141538007000215dc2ac90bf0b1a22c47d98f87005200042bb8559000e42fc2c688b11f66000c0098005054e130400e8fd10082358401d4041991e019c02e8cac803b3cec1228559035e01c40838ec30445001600e8013000a02ec00180110026000c000800528be159c00385770ab2080c020810b186e22bc02280471efe45ec02640478e520d342b380bb115e22c47bf8fb31f0e38f49b78f990a7e151421881070d6e1e341f783f10ede011c0468fa480831564009945f0406159c2bb87a502b21a343e5865b00820c149ac83d3008b22bc4588f7f1e320b6a020c34d0eb61adc373843d1f32062447a87710bea2d92002c005003b12d400380010aee15642c688af11623dfc7d9801c800b00140038001000615640098041008a081425a8003011e001c00085770ab2004c2c688af11623dfc7d98f8726de34247cc810701461adcaa084fd07da067c023804d135a45ec0928ff305b501362208be2808f0a8c15f837d024a009449d817301820282022c39f14e2067a020c007000215641db87a5012900f66528943186100ee65d8c63170e3fca014d25b00a24dba002c007000215dc2ac90bf0b1a22bc4588f7f1f66001400ed05b00f9001600085770ab2001c85f858d11623e1c7d988af1efe000c009801d04060e647cc878b26de342435b863f020e028c27e8fbd04e60aac82d8004803b15dc2ac90bf0b1a22bc7bb88b1073e1b8c538804502160dfc26185c2800f090c000400597ea2fac5aa8be90c1e00a2000c01300020a9c1558003000a02ec00e8ad10ae62a9425a867d000e2a5c58a8399145e18fc01d8b09097e437c1f38b0d096a15cc2ac8f6f1e963d1cab88b9f116a1ec435b8ae5119e0d4c8f8869e807719f401d843701522c32003c01300020a9c003401d807a1172008c08f097e0f9c36c85e50912)) (q (ReplayFast.packedGroup 6 0x1b41ee807b00221f3c01d80a500fa0e2c1ae899b04b2059c0b185510abe028c10182d30122040c31482d1011a0aa431f930112b23e5c0194091897e024415a42d180f61f3c1ee81030c52023416842d387ba01ec16981030c163d52169c08f0fad00ee1ee806d002200ea168c0330be618842e78f58807700ec166c43926dd00ee0d192d91226466c35b86c50c7e193c105818902ca047c05d93d880230f7400882cd26de244c406863f0c9e3dfcab981650176437c279803b01e2038425f82c9035e09146f1829920762594a9342cd87520f74974801180f602941c585811336059c0b1855f0146080c210801100820d846b080db00be285a164d05b0219052e0f3917b044901b6036850300f604240e0838b00824dbc7d9881710d2240492f863f114a46ec816816d0392097405d8dbe80db07a403d810926de205c4808fb310d215940e0838b07ba1e2435b82cd036601b40e2945720b2083c0e384cb09ee050c39790e280db0f7403d810903820e2c2b2936f102e24043c482cd03661adc1648fb310d20d4c168814b02360b4c091872f05720c843b7806d2a750b4e1c582d285a301ec08481c1071615949b7881712021e2416681b306a61adc7d9886905e60b44169c27307890b461a9814302461b3499a8500859b1adc36286c3038a470c10742c980f604249b78fb310d207041c590db01e60f14139887f1c35000600092c0858b0004a25400d80020032160c0010f290aee0009250856700044a642af80022912152c00127d50a7e00094d8853b0004a4e429b80024a8a144c00128810a1e00094a484e70004946427180024b3a137c001261d09b60008c7884d700044c7426180022ea212ec00115b509660008c1284ab0004548425380023382126c00119bd090e0008be48483000460f423f800231c211dc00118d108960008c5e8447000463e421f800231fa109c00119b5083e0008b30841b000463a420b80023282104c001181508160008ce68407000467441f180022f4a0f4c0011671079e0008ca883c3000467741df8002252a0ecc001163907260008b28838f000458041c580022bba0e0c001162106ce0008b408363000464b41af8002322a0d1c0011961067e00089c8833b00045d94193800231020c5c001189106260008c2c83030004627417d80022ee20bdc00117b105b60008ac482d700045e7416580022f120acc00117a1055e0008bd6829f00044b9414580022d8a09bc00116ad04ce0008b50825b0004556412b80022dfa094c0011731049e0008b9a824300045c9411d80022e3a08ac001171104460008b96821f0004602410d80022fc2085c001182104260008b428207000466840f9800232d2079c0011689036e0008cf681b3000460a40cb80022f6a064c001199d03160008c38818700045fc40c180022f3205fc351229102be122948d1f7d001e2c08006815b1cdc99240a5800232ca04bc7810f0600d2049cd9d0c5101de0d0839b1f622334863403b86d64342004c001008206040008bf1162200ec0008c2d001232cc40c8cb0807700045f88ca9162230b4000867d019e250482d8c971036207c7d987e727f6016c650803b1915014602b80418002024c00480770026313c6778b430082282c63e404180020024627800d069a01040288c13035602b45cc4051800200246278001001219f4067894120b6338440d881f01763ecc3f393fb00b633a40088cd0808300041a68009189e00345ec8041182606ac5cc81b529820c4467494af19c1010600080090a2e2f62009c00100ee00340498041002627246258aef183e15f42da8475050e45ec5d9832927d60b3c40d808d1ad206947c38fd324b626247cc826d20d2068c62086b71a0e02cc01a822f05860092026c1311efe214c0284013800201dc00983bd00824a34006804d048a025c19493eb065602345808c790b02515c9f88c75103649240ba83ad018204944c4829902ba31c40e984d6812f000402682510aca4a341c6802916020ac47ee8b310786290c434864d00f22ca2026c001251a01341958b010b6a2ee2026c001033900a62b2838d0eea545caa593ed1486219c43486c10d961904326884124363ecc9b78109021a0b3442f8097015e1fdc3e887d3117a032433b81c880270004026825100824a34006809300261604014832b294a27b41434029800216041c687752a2e219c90d8287014a3032009c00128ae1594946838d0eea2b6c5808b31205a0cac15889d3132e219c434954b031a1adc429911f012e004c0148107021a090404683552585010600080411392312c577857d075216d4732886710d23dfc924809b84ba05d2026c001258215948bb8ac517a62ea44c782c080830004049800d069a01dc04d81ab009a02fc19b93f1172a2ab41a0881b0afa010205fc34d1d61013600080bf0b6a01347ae40bf80022d44056c3371d61026e03b80930136000412892c107761ca41a682f9071a1dd43d2800d0e8a1594056902d0b1248b443388690c7e190432686470d82486c7d993f11a124dbc75c80a302120434166885f046e08fc13a80af06da1fdc18f88db0fa222f48018717080e3aba056c00125820d3456d8c0d134a15f4a2b8c0b014a0cdc9f88b57103602349248175075a0304092898906420c8c0ae8c0506f2075c26b40a58afa0e3487c9517025e) (q (ReplayFast.packedGroup 6 0x314061823b226e030400c806107b2004a062c1d900f6040c00b80c303b20ea403d8103226e0304064832b0662031412f8114819301ec08181d9075244dc06080190052269c1cd80c480c3006403d80c9020620bc03080c303b20ea48ee80c507360f6412f8271134d018603d80c902060e341d38061041208ec199824e80c30e9c03d8103071a0184127d25303b1082603d8103068a0e6c15c8d3f283e07620efc76d0d5a1dc2097c57d07520e343ba931d078a219c4348f7f24363ecc0ba8d09025e093a0c7c07b04b20064058c10d04c216d412e40038002000c332810e8007000ca2b820880070b1c00080af02160e4c05883c304ee000c009cd61002502c62b388691f663e1c7518012815f2774086409d87261dd411c818f2371016e0ef8314807b159418c8170804f0b9c3bf83bd25b644fc12280190532027414a839b0162016c15381d31bc602bc051803d0aca0c3401381c8807b02941118129007a094c19889c4861b1594013811d0362185c11f405b9a8e016a15dc2bb03610a0e14180a486170e341cb816486130e441c58188860f04c40f0424ba17a02ec7d84235877a0bf411a41918032038c1ea40a18496483c05082991fae3f640c84305812e29e2169c19d116e064a166cedf0d263b82162c5bb22124df2155c64f030107f675a8e5f03fa3b7a153c3b922bd0a8e09481330ca60472142c3b911d509fe9fd820284ef04dc1678337021909a6334829b1e01099e334829b1e05098e3bb877501b5091e0d88193065608fa10ec1890416515c05241f58f9602a20f4c4bf0535077e2b08a3911fa222432684af22e6114447f87e904fe137441b41718cf647147fb8f7b0e36241a0a9c62511f2174cab9413f8cfa0972066c07b048d031e4f781c8804f193452789888033003403d8019004e0aac1538033018e043412c825d041200042c092e9106a3994083810b10ce0d4c7bf850c818f0a9c155800d006601ec00c802704a204fc0e0820f02120e2c4f781c90176031c7b980f2818f000403d8109106a06cc1a989ef039212fc33e855f0716077c0a9817103d2031c0668285108621147c3886d294641ac31f82c1230a0d1a066c1bd037e15b40e340c7898a1dd42af80c7019a40b44338869113a21242cd849a82e3000441a81b320e214040e382c1037e3a4a0a9c353000215bc2bc834703d2071c1609071037e0f047488867092a265209fc2a705560034019807b004e04fc052820b0732054c0d1912b02c323d47bf82c882a7033c2c0867d0592207c4108845121a0a148a081bd037e03e42b68224827f01ec1538017020903be3008e0908950066153807b060a0a9c1558033001a03bc07a807b060e0d4c0748027003212cc77e401984d211f413380190362043c1ae81c8820b0c2c08440df858a1a347b0408184e604341d981c0806704b4095835d026d009e013811f0019009e07782ab054e00cc0fa80270a72159c006839b01d204140ae80df01ea04947d78a7b01021bac87982cc81030b1c2b384d90102015c2788f36820b009c00682c70ace136415582a706a60d14040405789fa1ff481a844c804f03a4006839b006605c41f581f501de0aac15380df01ea009c26584d309f6346436f8057268604fc0a9821d13ea3f6c0828277004a4f3c31380a0827f098c0ae8a7b0142150422f80350bfa102c13c4057868a491a013c00d07360b1c03d81710066319c0fa84d901de0aac15382d309f6346435b8081068a0a8c12382d104c605742b2813f004a05846c78057004e48b2169c00d07360b1c26c80ef05560a9c27690f301020d4c0ae8125059b01ec15382d305a200042c0908e810301ec12382d10b0202040d8894102190206138808082e300cc07782ab09fa003421086f301ea05c20fac0ef07da0b34006403383ea00cc07782ab00f6003416683f1061107d615585690ace0c240064033855601ec00680e901ea0c247e681f50f9e00ca0facd192652151467c848a80670a9c15580ef001a03d418483050ce6404484f82a701ea003416380ef05560c3401981f51bb500ce07480ef05560a9c0958057006609a468e430d825a183c2598f4c83eb07d4185c35d04b107d626c80170966160409b8ea503ea0202182c1d9035e0c1408143099e760c1e31487cf055e3d52182c0170185091e084825312820962058c2470162028422f866286074d9c1124301853619a426084b31ea10bfe23f8da685ef424c43442f5a34a2292178c07b02f50bb63599186831706044db818a85c73e2492f42df8b424e9a16ed0ff157e193c59642db8c9e3e2445242d982f61b0c0ab42d78e4627f204fc09f00ed0b5615580bb07a90ade3ef82b6850706c43298164835b219c4208282835301ec3e740b783521b3a02dc39b070638440d680b700b50b4e0e081b1044a079c58d807b014a3e1c4c442d1821207040e485650c9a00042c442cd816e554215ac225066a068a037c7cf051201ba0b3c10d037e089205ac10913120722036c64d021d016e1b68d7e808b0e348bc4033821a07042b383e7059206bc2c0867d019e207c25987e700b6129c02281e707fa02d42c28a7b2289004603680110065058e099833d02ad0246215825f03e245ec0be403b881e10547b8403380660b341d4807b04a60e2c965827e806701ec05281b126de205c48089888023) (ReplayFast.packedGroup 6 0x402410e40058e4e00440068005005201c4184805f201e19b401b8f130392048c1248d61016600bc14b8327032900de1d4801100be00dc18483c5075221a489b80c0806f07140cf80dc8053001403d8011005200dc10e809b000a00a401b805f0132515c195820c813709cc002802901660044184805f201e00342c281c50482067c2da8581033a03149e68329054a02341d681a524be0bf431f822f017a29ea014c0110612017c002900f0cda161439385650136136413c83fd013a09cc01481c5032628e42c08314805309cc2b280ad047e07241238119005102b651c88f51202169c056409d838206240d88581095e1144a2c90130941026e02f801106120014807866d01363c4c0d8409b80be1594002900f0cda00442c287270136091c51c88f5015a0cac04e81c4815b071c04ec581095e146204dc27300be004404d809984e6017c4a380290131026e6cc8192813302640e3408383120894825820a80e3051c06a81db0509017e03d81090b0202940088181070e01c402f922b21f221a40928fb31fe609fa038c01100f606040528109000a06ac09481b52012080a002c07b000a01ae08280a4800b00440068071013601ec002806b0002094404182cf050e00a204dc011001a01ec038800500d609740e3809906c2031a04cc011038a0cac1588fdd041d001639383bb1f8a050c280834d2012358400290468107005c035c0110b0a1c9c3bf806b038101fe16481c080d706240868581019e06e40d8806b04160584833407180e204340b2823903820ecc008818900f6029432782cb108633ea038c071000201ec03f817b0472020c11181231f8a06f433681ad274501fe03f83550022003404c819d01363ac4195817c81374024a2b8158813300040088083013216d40e28f65041d026680485b5038d020e038823900fe0d54008807b176a00342c2872705f23ac41958083038a0d8404c408386aa01ec041900103d6528428f90ab0a6e15240a081df201a3bc437e4083811a0d5403d800d0456062c155818d211501c6008807b04b201c41438261176a00042b2809a80ff01ec0088501054a020403f8bb5010609642b282610137193c8bc4083802201ec03f8bb50a02020415285850e4e1dfc1e088691f0e039c041818105a601ac0c54083847214040408011054a0f0443389a100f6003433f826f044634cc88f407f8a02020403d8011014a0894095810d02ca0624158809c80e3000c167401186a6004202dca3905362764109401180b601ec05289bf00221bbc08681c109a601c4046815d0282064428b816480e308940869343027a04ac0df8e8680b7004437789bf010201ec082838d0eea44dc1e280c9003b219c4348f7f2436026a008c07b0e4e041c00886c9137e134c9838081003a4ba4082401d80f60704052810d019e23dc164816510360e6c00c80e31f0e453c6c240118b0a0074056900f0d061ba43ec82fd0e4e004480882910ede004c2e980b705fd004600e80270b0a02b480786830dd21f6417e8727077a0044269811b0ede44fc2ea85568023041c03d82a90ede3f7c2e9801301ea054c00884b305363c8200ec5850e4e007402d836b05d21f14041876e803b046c08f89bf003a1c9c0388ef100fe04f401989df016f05340aa407f8ec226fc778801300f61614393861b011a0bbc1fc807f0f8a54ec11084b31d9d01fe00985850a06060c84b8e5d096609a414d8f4f1eae3a8403f8dc880e31dbc17584f5016e0234038405b937e004c393805b0ede0bac27a80b7011a04e411840b7a68604f40f9803280b7007426084a9137e004c2c287271de21d8404187c506e60dd41bb953b2a42016c05b813d0c4a17cc28f814d05fd02de301801300f6185405b808d044243c417f863f0d420a3446a82fb10e2088c121902d0449020e4df801d1de2130408d811f09a616143dc8183215a17bc84b868b0a8a15241fc8fa50c76020c170930101da08aa00ec5850e4e1aac8f581cd003a425c26085971b5a13d40759300839b0a841b583730d56004c03d87270ee21db42f7952109ea1ba40e686250c660a340ec8d570b220c0209ec019055901ae265806b212204f40e741a780f60064047866905360a8c12581ff03ee43f40d3424b80f60064151829b0cd2023c6e9826703f639dc00c808f21fa436400580f5240508be3908d24812b183404a875083ab3b441668ed10d2a1a5c772407180e21134009403b9f6e00ea048c4b90025016e4178fbd08fa11dc812403582da01ec3e582f104760d5404682a903aa1a742b283a9058e01ec2c0805b0166092c7cc94a30d6e18fc91f8d07045e00d43ec82bd05860244012881b20d234fa125c355011a0eb202dc56507520c2c14d816b00b6497a11dc26b05e209842c084e881cf05b413582f101bb031473240d98ec2401c1794089857201ec18f856d0772036c12a80f909d20362041c0890106037407390d28413006403d825902120334a6180bb046e3ec20ecc1a100320dcc1ba8d2325e6092a0d7c2f10a2e096208ac4472a02004a081c3df002503260b681c106a603241c5807b0032009c084829305ee1b52064c16d03820d4c12e807b0032042417b902c8027004c0d740c5875244dc433886901873dfc04d40c1a7e200a204dc5810752026c92240618686238a009c82f00f6040c0ec83a9002e)))) (q (q (ReplayFast.packedGroup 6 0x3bc7cc86b7208d0126006807b014a1ca4124800503560a4c09581650c9e229432988fd0362233c0598121047a0c9c25f8028801f007c3948005001206ac0f381c10afa003403d80a50aca1dd412483bb043a003c0d88989095e193422888a311ea244c1ee8849020e130c116400f869a533401780b30ace351c11e8187064e06ec1f8800f057e01242a2848d01c20c4c13294ae80f300342b283991f0e46ec45281b100f2059200fc01f00f600141a6800912f2049404380010012003404991370191024e1c5950d0b6a21a4097909303e1021e000838b0212485c0f0401f871601ec002800d0356010414992c512f20464092855f003e04241d4858107ed007e020801f0192194c04381c8812319a414d8ee680e72ec41ea405b9b9e02dc79940579b4e02dc76040198362006412640558692074491380930be217bc49a4047808e0622022c0af0215008607c8711044900660b58021008a08fc02a839b06660e941c683c310ce21a400c88411f663e1c2b2816929463f4c92d80a30c7e043c0d08275023a08dc0df8281019e072202ac3a500ad0116010804500aa015e8ee819280ab05ac010805502d600841cd8565008a0cf441a89191352084a02ac061023901161d481c8804301ec129401f87520e342da83c5025e219c434898d0185003603d801f008a0154006914b04a5003600f807b00320a6c022807300ae00340108345008a007c03d801905520a6c33487cf054604d47884057801a00841a28045003e015c26c807b0032024415486cd0536016c15181a711fa233c0904091803e01ec00c829b008a01ce00080570aba162202ac045003e015c00c82f102d61574178864d01ae05b2022c01902ca01ec0528019003e01ec14d80570aba0e5c3c588fd111206c415d8072804301540e080550122007c00c8045039205b416088b7055223f4010825c817305f41988132808b006402a809100ae157400f809100f60b741398044812301ec08440558032015c00f80e70122032c03d829b0472015405c825280ab0ecc02a40cb80f60a6c05281b10aba0e5c065878a8123039c02b807b01220aa412c810d00020152048c01f00f60064334829b01ce015c26c8139014a06c4095855d072e1e2c47e88cf027a040c1948141034e024408f4141844a01ec052800505ea03e2081c07b00ae006400f829b0cd204e4052813d020606c209ec12b09b2068c3e786c30c1a3d8c37a8f5e8273006400f807b0536039c1d485b504a6088c09483311a6221b4467810300fa12bc8a84103803e01ec00c86690536015c26c800d06a63c443e58005034e0fd40818ef281cf006417881650752007c332816a8197008447e401f80f6007c0068109003205ec1ca80a52a1a032c1d4886710d609647bf87e5055204a4073822305720ee41a2930301b602640f0920d024a280c4bc870100fa04d418b40e7aa1a21ac3f288671efe45ec0f080e71ee6036a073c3bd0b0a001403e87cf23be065a065c01900f6007c0bd86110149025600b81b2803f006404a801f0c9e059200fc0950032059400f80570aba0e643c588f51082025467d81c0812b007c02b855d00f600641d39177074e1574135816d02e213a491680cb0afa039c16c401f80ae157400c801f04ba0aa4043c16d114a23fc3f488fd119e20f403d811b0166193c0e083990b120e14a96891306c609cc14f81350146041c12d83c9031a021c02483e90241007e00c839900ae157400f83a92a1a45dc044c26b0189007e02b80190732059445288fd119e20f447d87e511ea3ddc7bf807b021a0aa408d864f0aba1dd40068913020e16048c88121003e03e4047836d06d602541a2809903ce27e4038817702e60d8c092825b12f20c740c6828f03ba0bcc81a8d7a80e3127424888c4803f193c4898107114a23f446788fb0fca23d47bb8f7f05ca13642c0919101f21dfc1de8095057201c41a2887705164e7c00f92d104fa022204ac64f044a45ec0f380050b0a03ac0d186c30129048606a811f80261a82076c30b01da1e2c3278165002e05b2076c90110e223d47bf827b00d740b403f405780ae0aa403d806b00ae0aa40c7801901da047c0e088a511ea210467d411f80ae0aa40008019226e03b6135816505e205b41c58001018a0f1202bc01900ae056403d82030c9e048407682050c1a083c105833d075234c4022886d0a4a233c350869b092e3a5202bc0ed00ad03d60b2817d03e211d40b640e982ca07c498e816c80af003403d80190f9e046c0748345023e056c07a813d00ae18a415781391e9904f614d86691eb104e66ef80c7017a3cbc7a084130e32347202bc3e7097e015a074c01900f6003408d87cf023e04e404780f501d2015c90e841307d60a6c3348671214a39fa09cc07b02361f3c31482af1e1e04d405281650c9e03541714135867a058c03e85b50365046e0998129025616d409640eb84e203ac09540ed801a01ec00c80ed258a046610181590b6a083a076d2c5041503ae13882b481cf00140f840dd88321022009c60f002503562598012818f10a400940c1884a004a05ec423002502de20f8012815b1074009409d8836004a04dc60b002501de1a780768133001470d40738ac211ca038c34505d9017e00c84f2802b005403940378aca38f2014c00b0269004625f81ca800b0014014807b0022) (q (ReplayFast.packedGroup 6 0x1c0468084800f000c0468006802b003417d821504d9003e03d80010f95001e0019041001a396c03d811b0122000c00680070ece3ac2003c00d02b63aea001c003001e003403d834d024600043e5880f0032187c67f8007007607d41dc842b05ae3fbc1ac80e100290066000809b001a01ec08d8127007a4d1c0964003801e00340008003000e00ac842946a800f000404d807b00c2022c02d8050800706a4007800d00f6000c00c801f069208ac003800900823fbc8ed805500b20a0c01f8e0a800f003c0d480190002003403d80068033003403d811b101e0d141624003801a01ec02d80030772244400c82c5023500660a18349008650f2007c07f03520084040801100f6011c2c280a304a2021c04a8289008a017408b82d1019a00646cc800e80bb06a4006807b00b9028e01080a30aca03b405840a380f6028c084404780fe00840238087015602a401ac0a50069021e006807f03520084747817f00f60bbc712803320de03ac13781671dd60f1c062813e80ff00840408011001a00140048353010e02941cc809d2126206c43483c500fd029603d8109060e088a04ec07b2832021c0088005001202a406480e904c20594135816f09d1021e008800500120d4c040803501520324043826102ca09ac0f8857d09d1021e00690930b0234d201ac07b010e0292010c011006a0084013809d014e02a4055c0f502ae0594199817c813b009c0d483bd001a01ec2c28067015e38842ea937d0235008601a81a9002200340238067003e175404e937d0041011e0208046806b004403d8005014e02a401a80410382089403cc1e7043a45ec03c881a8153229447a8f7f0152052c0e040a984e644da01ac011004e00141de800d02ca03d405c801f0c2a00d49508234814f004403d8109014a088c0f080410afa04c401380b505e100f6096814f026e00f409340a380f606ba03ec7670351019e1de81c280b301ec16f800d00f64e5c9d985a50c6e08d450c8010804304440d4807b0252051403385ad27f1007603d93ac8023026c010838d0146016400e80f3015615fc008890f036621c482c81c505ea032200ec38d00f6098c2da801d2a19016604d8021071a3dcc10f403784be0102015c07b0055008611281c1006e079c09880a3241a00dc0f3802101f215fc05187aa806f03e404d80370416026c2b28399038203e4112800d00f61f2c03e867905ea01644838c3d02ca06c47c3863f0176419c0c490e1015100de26580a70ace01f401b8906814f01640d8409b80f6029499680da8133464407c409183de3a1a023c04703cd01f69f18302808708ac119804323b5016e04c87cb204200ae00681f4802f1f2c04840039ac206a40a18d61000618a41a4801f0055000e03d800d1ac2000c157809b011a015403e81a30366005c0854003801a358481080df04ae000a015c05b0056188202dc629003e18aa00ac01500b501661cc91bb11fa233c44488f51ff63ddc32687750ac611448c884af0cf215fc86e8fc7040e44cc7d3917310921a6425080a7015a141402c80d10ff6037205ac3a90b5d02560578629003e0ef431580950f7902be513801f0c51028e14e829f0381011612c8045059d027e07b81150906075204ec00106ad02562f790ad0c41015e2738184809336846d180ad1b5100c67578d9f01823aca017c967104e216a00fc01f0ba618740188049042e086c808802e809300c4024861d0c36168402b90c10129015e00f85d30c3a3b3c1148056805f00bc75f405b80b63c8a018c0f10c3a027480882170ba600c204ec0490c3a186c2d08095801a367203bc02d0649015e78f8dc7016e3cc2024c2270c3606a476e403180ae3b22017cda5016e3b1a00fc61d01a9005600a809d017a370200acdc5018e3c72008c3332245001e21581f4800718a41578ee280030be40038011006201ec024801f04a2005400c8563005e00041c583c510d23ecc4338f7f0b02416c0ba810b04b2000c09b883507b500be008804900020e2c018807b078a21a47c380b4803f00041c5802f078a007c4338f7f20b6043ca6e8260802b0124018834900ee0bbc00a80cd03ae064203bc07b002202640204049800e004403d800d009100c6008800700f600340188049813201041a2802708561f3c08d81351d7500c6006807b0022001c01880bb0f9e02640828041068a01dc0198093299606ca018c01100f6001c17c802f003e08ec008807b0c2216d412c401f8212277400f402f8216025403e401f80020974084816d211208e40178868802301ec05280070346007c0c486c501323ee400488fb0fca00440b2808b13c604aa008c07b0132079c0d180a51f7223ec44c8a3d041600341dd91050ca604ac0d8808d03a20d2491380b300aa53fc115801106b1007e03d80a5001a001c0d183bb003e009c215816502561f3c32791bf26ba3b9a017c3990eea3ecc7c3836926de34247cc9127006203ec08986b9056d007e0e0810d076626fc0f3807b014a033c00f88f702c9007e1a2800d26c24922007c07b014a262447a8ffb0b61001e00f81c1001e25e40928049021a00bc00381b0805f0704024810d076625e42b68069000a079c2be800d00f602943948249069a00bc051809f021a2384095922f002619f4770409f83820ecc006808d013e1b840b240a3869a023c25f80f7075a) (ReplayFast.packedGroup 5 0x1c640f2927f2396078c8b591d10b42002c00d844b089240c425f83fa8037003400185e30026380c24f8ee0802f000c006807b003a006c14d8009258a007c011871903ca49fc8e581e322d6168404f800b097e06dc1fc8049002e00c2011c003001a53e4744808f0025007e03d809d04dd007603d811a8037000c006807b003607940f185a105be002c0db81fc8037000c00681f329f2023ca8780131dbd00160028010802b003414980270021000e00180078352003476e4003800e00040158007001e0d3400185f503a2005431280390ba21db200bc1fb1cb50056003800303b60ee4000800d00f6005400d80b301a6005c07180a0802b000c2fa8619012e001c0ed800101360e641a6807b002a26440118187043a3dcc159401583a2076c000809b001e0d34006807b028604ec18d9003004a1db435b8f9911ea3ddc00a84bf002e0f640208099038100560478001001a01ec222802907da005c1ec80410439001e001801d0076074c00883bd002a001c233800d007a07e40a4815f01fa03fc080801f20063b346d780a7001a38bc00182191d76084472d81ed005a014c919802f00ee1fc402188a1007e3b9a021c3bd0006003403d86691fbe16943df8e490c3e1d6476290af2305007e0018219003e17d403d81a90ec21d7406c86b507420c1201ec003003a08440068e5b002200ec1de8015043207b4003846700f600f46d78ebb1c8e013c016807500ee02943f88eed114200fc7738fdf0b4a1efc3ac8e48807f191c327819a807b00ec00a8003003a001c00681a90eba187c8088215007a029a01dc0150006007410881ed000e119c2fa8603001a01ec800900d009601a40328e5b00120b1c01d81a90eba08540f0803d815207c201dc00d1b5e3b347238e07005a01d405287f11142066424982da802b000c00e82110432007c0f6801108ce17d4006807b000a161400a86210352400480693071b5e3aec02580691cb6451442880771dd9007600380110006119c006807b223a1c6401d800526d218a400e81a91f8607a4773403b814e0064010c0a902c9006600c80b90b6a0b0200cc273128e03d2003c00d000e01f476e40078022000c006807b000e09141de80270032500c38c93ab004200146c9806e80430a940068041038208940f381311c7d00660038011004e000c006801f0422005402080a7038208940f3925b1635005600281a900cd001e00185f5223a40048068069002201ec00a80051b2601bc0038208802b002401a8007801a424c03982d5103621a4035806c800700340018007003203947fa808f02b6054431280630be2147c19180148033023400140078006))) (q (ReplayFast.packedGroup 3 0x160028011001a002c001808d001202fc04e80348023002c0538011038200dc054816c8023002c1aa8011014e01ec00b804100f1005e00580a7001a023400180bf004200340468003017e0e642da80892a190046053800d038e089404980408017002c05387750aca004400a92c50032082c0e0822503ce059426283af026215f445288f51efe212403881788023002c00883bd014e003402082a50312089409581e701060ac400b805701e9005e0e083af001a091402688f51312497c7cc81b10c7e1adc05d805f06b63ab2005c00b06a60022005c00d00f6005c128800900660324005802304de024c0b3400b8006) (q (ReplayFast.packedGroup 1 0x141a6800f000237ec004800b04ae07d2005c003001a01ec08d8ebb1dc6004c100808f1b5d002604d8003001201040e080992576241a004c0150055) (ReplayFast.packedGroup 0 0x1c001800d00f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36717 : (runProg 6 (evenMask 217) (s36717,get4 s36717 0) p36717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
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
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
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
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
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
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h56 h64 h72 h76 h80 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s36717 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1009,(R Z4517 u96 96),Z1009,Z1009⟩,⟨(R u39 Z1771 39),Z5552,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2617 113),Z7103,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u76 (R u72 Z172 72) 76),Z3649,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨(R Z1169 u24 24),Z4692,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1967,Z5705,Z1967,Z1967⟩,⟨(R u39 Z2807 39),(R Z7563 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z447 65),Z3879,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1374,(R (R Z5253 u79 79) u112 112),Z1374,Z1374⟩,⟨(R Z2188 u108 108),(R Z5983 u24 24),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2999,Z7707,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4317,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1498 93),(R Z5370 u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6744,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1028,(R Z4543 u96 96),Z1028,Z1028⟩,⟨Z1824,Z5596,Z1824,Z1824⟩,⟨(R Z2675 u120 120),(R Z7214 u64 64),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z244,Z3722,Z244,Z244⟩,⟨Z1199,(R Z5195 u79 79),Z1199,Z1199⟩,⟨(R u39 Z1998 39),(R (R Z5733 u96 96) u112 112),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z7607,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z505,(R Z4198 u79 79),Z505,Z505⟩,⟨Z1409,(R Z5275 u79 79),Z1409,Z1409⟩,⟨(R Z2240 u108 108),(R Z6354 u24 24),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3028,Z7743,Z3028,Z3028⟩⟩,⟨⟨Z920,(R Z4378 u96 96),Z920,Z920⟩,⟨(R (R Z1552 u78 78) u96 96),Z5419,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u113 Z2506 113),(R Z6819 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3208⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3536,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1057 29),Z4584,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1856,(R Z5620 u112 112),Z1856,Z1856⟩,⟨(R u56 Z2736 56),(R (R (R Z7336 u24 24) u44 44) u108 108),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z300,Z3773,Z300,Z300⟩,⟨(R u93 Z1293 93),(R Z5215 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z5760,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨Z2953,(R (R (R Z7645 u24 24) u44 44) u108 108),Z2953,Z2953⟩⟩,⟨⟨(R u76 Z547 76),(R Z4227 u79 79),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R Z1437 u12 12),(R (R Z5304 u79 79) u112 112),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2319 109),(R Z6450 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3047,(R Z7786 u64 64),Z3047,Z3047⟩⟩,⟨⟨Z944,Z4442,Z944,Z944⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5457 u96 96),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2525 49),(R Z6847 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1121 u24 24),(R Z4655 u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1920 u103 103),(R Z5660 u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2780,(R Z7509 u24 24),Z2780,Z2780⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3855,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1341,(R Z5234 u79 79),Z1341,Z1341⟩,⟨Z2153,(R Z5809 u112 112),Z2153,Z2153⟩,⟨Z2983,(R Z7674 u24 24),Z2983,Z2983⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4251 u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1473 29),Z5346,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2337 45),(R (R Z6630 u44 44) u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3089,(R Z7839 u64 64),Z3089,Z3089⟩⟩,⟨⟨Z982,(R Z4472 u96 96),Z982,Z982⟩,⟨Z1735,(R Z5516 u112 112),Z1735,Z1735⟩,⟨(R u113 Z2558 113),Z6881,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3427,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1015 u24 24),(R Z4527 u96 96),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1789,Z5558,Z1789,Z1789⟩,⟨(R u56 Z2639 56),Z7122,(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R u72 Z179 72),Z3675,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1173 u24 24),(R Z4700 u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1973,(R Z5711 u96 96),Z1973,Z1973⟩,⟨(R Z2835 u120 120),(R Z7572 u24 24),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u14 Z465 14),Z3883,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1382,(R (R Z5258 u79 79) u96 96),Z1382,Z1382⟩,⟨Z2205,Z5998,Z2205,Z2205⟩,⟨Z3006,(R (R (R Z7717 u44 44) u64 64) u108 108),Z3006,Z3006⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4326 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1502 29),(R Z5377 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6793,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1034,(R Z4547 u96 96),Z1034,Z1034⟩,⟨Z1831,(R Z5601 u96 96),Z1831,Z1831⟩,⟨(R Z2679 u120 120),(R Z7227 u24 24),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u14 Z264 14),Z3739,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u72 Z1233 72),(R Z5201 u79 79),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2030,(R (R Z5738 u96 96) u112 112),Z2030,Z2030⟩,⟨Z2916,Z7618,Z2916,Z2916⟩⟩,⟨⟨Z525,(R Z4203 u79 79),Z525,Z525⟩,⟨Z1413,(R (R Z5280 u79 79) u112 112),Z1413,Z1413⟩,⟨(R u45 Z2300 45),(R (R Z6374 u44 44) u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3032,(R (R Z7750 u44 44) u108 108),Z3032,Z3032⟩⟩,⟨⟨Z924,(R Z4403 u112 112),Z924,Z924⟩,⟨(R u29 Z1556 29),(R Z5426 u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),(R Z6823 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨Z87,Z3560,Z87,Z87⟩,⟨(R u93 Z1077 93),Z4596,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1868 u108 108),(R Z5633 u112 112),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2746 56),(R (R Z7363 u44 44) u108 108),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z317,Z3823,Z317,Z317⟩,⟨Z1315,(R Z5220 u79 79),Z1315,Z1315⟩,⟨Z2107,Z5776,Z2107,Z2107⟩,⟨Z2962,(R (R (R Z7653 u24 24) u44 44) u108 108),Z2962,Z2962⟩⟩,⟨⟨(R Z564 u79 79),(R Z4232 u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u76 Z1447 76),(R Z5311 u79 79),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2324 109),(R Z6487 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3056,(R (R Z7801 u44 44) u108 108),Z3056,Z3056⟩⟩,⟨⟨Z955,(R Z4449 u112 112),Z955,Z955⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5462 u96 96),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2530 49),Z6858,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1134,Z4666,Z1134,Z1134⟩,⟨Z1937,(R Z5667 u112 112),Z1937,Z1937⟩,⟨(R Z2784 u120 120),Z7516,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z3860,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1352,(R Z5238 u79 79),Z1352,Z1352⟩,⟨(R Z2159 u44 44),(R Z5845 u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2987,(R Z7683 u24 24),Z2987,Z2987⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4269 u96 96),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5351,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2361 109),(R (R Z6638 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3099 u108 108)⟩,⟨⟨Z986,Z4487,Z986,Z986⟩,⟨Z1751,(R Z5532 u96 96),Z1751,Z1751⟩,⟨(R u49 Z2589 49),(R (R Z6994 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1019,(R Z4531 u96 96),Z1019,Z1019⟩,⟨(R Z1813 u103 103),(R Z5578 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2648,(R (R Z7138 u44 44) u108 108),Z2648,Z2648⟩⟩,⟨⟨(R u72 Z186 72),Z3684,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1181,(R Z4705 u112 112),Z1181,Z1181⟩,⟨(R u39 Z1981 39),(R Z5716 u96 96),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u56 Z2841 56),Z7580,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u14 Z478 14),Z3914,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1386,(R (R (R Z5263 u79 79) u96 96) u112 112),Z1386,Z1386⟩,⟨(R Z2212 u44 44),Z6006,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3018,(R Z7726 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z895,(R Z4350 u112 112),Z895,Z895⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5388,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6801,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3196⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3509,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1039,(R Z4551 u96 96),Z1039,Z1039⟩,⟨(R Z1842 u44 44),(R Z5606 u96 96),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2705,(R (R Z7258 u44 44) u108 108),Z2705,Z2705⟩⟩,⟨⟨(R u72 Z276 72),Z3759,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1255 29),(R Z5206 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2035 39),(R (R Z5744 u96 96) u112 112),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2934 113),(R (R (R Z7636 u24 24) u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z531,(R Z4208 u79 79),Z531,Z531⟩,⟨Z1418,(R (R Z5293 u79 79) u112 112),Z1418,Z1418⟩,⟨(R u45 Z2306 45),(R Z6402 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3037,(R (R Z7769 u44 44) u108 108),Z3037,Z3037⟩⟩,⟨⟨Z928,Z4422,Z928,Z928⟩,⟨(R u29 Z1566 29),Z5433,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2514 113),Z6831,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3242⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3570,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,(R Z4603 u112 112),Z1095,Z1095⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5646 u112 112),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2750 56),Z7490,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z321 u8 8),Z3830,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1322,(R (R Z5224 u79 79) u96 96),Z1322,Z1322⟩,⟨(R u109 Z2121 109),(R Z5781 u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2968,(R Z7661 u24 24),Z2968,Z2968⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4236 u79 79) u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1454,(R Z5322 u112 112),Z1454,Z1454⟩,⟨Z2329,(R (R Z6506 u44 44) u108 108),Z2329,Z2329⟩,⟨(R Z3074 u64 64),(R Z7811 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z967,Z4458,Z967,Z967⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5489 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z6863 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3317⟩⟩,⟨⟨⟨Z141,Z3619,Z141,Z141⟩,⟨Z1143,(R Z4674 u112 112),Z1143,Z1143⟩,⟨Z1946,(R Z5675 u112 112),Z1946,Z1946⟩,⟨(R u56 Z2791 56),(R Z7530 u64 64),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3866,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1356,(R Z5244 u79 79),Z1356,Z1356⟩,⟨Z2179,(R Z5856 u112 112),Z2179,Z2179⟩,⟨Z2991,(R (R Z7690 u44 44) u108 108),Z2991,Z2991⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4286,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1487 93),(R Z5358 u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3103 u108 108)⟩,⟨⟨Z992,(R Z4495 u112 112),Z992,Z992⟩,⟨Z1756,(R (R Z5537 u96 96) u112 112),Z1756,Z1756⟩,⟨(R u113 Z2603 113),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1024,(R (R Z4535 u96 96) u112 112),Z1024,Z1024⟩,⟨Z1818,Z5588,Z1818,Z1818⟩,⟨Z2668,(R (R (R Z7157 u44 44) u64 64) u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z201 1),Z3710,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1195,Z4722,Z1195,Z1195⟩,⟨(R u39 Z1989 39),(R Z5722 u96 96),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7584,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z495,Z3950,Z495,Z495⟩,⟨Z1404,(R Z5268 u79 79),Z1404,Z1404⟩,⟨(R Z2236 u108 108),(R (R Z6142 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3023,Z7736,Z3023,Z3023⟩⟩,⟨⟨Z904,Z4362,Z904,Z904⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5410 u112 112),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2496 49),Z6812,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3201⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3527,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1044 29),Z4568,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,(R Z5612 u112 112),Z1847,Z1847⟩,⟨(R u113 Z2719 113),(R Z7291 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3763,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1281 93),(R Z5210 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2042 56),(R Z5751 u96 96),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2947,(R Z7641 u24 24),Z2947,Z2947⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4212 u79 79) u96 96),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1426,(R (R Z5298 u79 79) u112 112),Z1426,Z1426⟩,⟨(R u109 Z2315 109),(R (R Z6422 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3043,(R (R Z7778 u44 44) u108 108),Z3043,Z3043⟩⟩,⟨⟨Z933,(R Z4428 u96 96),Z933,Z933⟩,⟨(R u93 Z1590 93),(R Z5449 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),(R Z6838 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3246⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3581,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1116 u24 24),Z4651,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5654 u96 96),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2769,(R Z7501 u24 24),Z2769,Z2769⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3843,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1329,(R Z5229 u79 79),Z1329,Z1329⟩,⟨Z2136,Z5788,Z2136,Z2136⟩,⟨Z2976,(R (R (R Z7667 u24 24) u44 44) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4246 u79 79),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1468 29),Z5337,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6544 u44 44) u108 108),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3080,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3080,Z3080⟩⟩,⟨⟨Z971,Z4467,Z971,Z971⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5501 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z6867 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3321⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3639,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1147,Z4684,Z1147,Z1147⟩,⟨Z1956,(R Z5693 u112 112),Z1956,Z1956⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R (R Z7551 u44 44) u64 64) u108 108),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u1 Z408 1),Z3875,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1360,(R Z5248 u79 79),Z1360,Z1360⟩,⟨(R Z2184 u108 108),Z5958,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2995,(R (R Z7698 u44 44) u108 108),Z2995,Z2995⟩⟩,⟨⟨(R Z750 u13 13),(R Z4296 u112 112),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1493 93),(R Z5364 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6670 u64 64),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z999,Z4511,Z999,Z999⟩,⟨Z1762,(R Z5546 u112 112),Z1762,Z1762⟩,⟨(R u113 Z2613 113),Z7089,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3417,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1010 u24 24),(R Z4520 u96 96),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u39 Z1782 39),Z5553,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2628,(R Z7112 u24 24),Z2628,Z2628⟩⟩,⟨⟨(R u72 Z173 72),Z3652,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1170 u24 24),(R Z4697 u112 112),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1969,Z5707,Z1969,Z1969⟩,⟨Z2828,(R Z7565 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z452 65),Z3880,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1376,(R Z5255 u79 79),Z1376,Z1376⟩,⟨Z2189,(R Z5984 u24 24),Z2189,Z2189⟩,⟨Z3002,(R (R Z7713 u44 44) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4318,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1499 93),(R Z5371 u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2398 45),Z6753,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3467,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1031,(R Z4544 u96 96),Z1031,Z1031⟩,⟨Z1825,Z5597,Z1825,Z1825⟩,⟨(R Z2676 u120 120),(R Z7215 u24 24),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z247,Z3724,Z247,Z247⟩,⟨Z1200,(R Z5196 u79 79),Z1200,Z1200⟩,⟨(R u39 Z1999 39),(R Z5735 u96 96),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2893,Z7608,Z2893,Z2893⟩⟩,⟨⟨(R Z510 u78 78),(R Z4200 u79 79),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1410,(R Z5276 u79 79),Z1410,Z1410⟩,⟨Z2241,Z6358,Z2241,Z2241⟩,⟨Z3029,(R Z7747 u64 64),Z3029,Z3029⟩⟩,⟨⟨Z921,(R Z4380 u96 96),Z921,Z921⟩,⟨Z1553,(R Z5420 u96 96),Z1553,Z1553⟩,⟨(R u113 Z2507 113),(R Z6820 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3538,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1065,Z4585,Z1065,Z1065⟩,⟨(R Z1865 u108 108),Z5622,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2737 56),(R Z7339 u24 24),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z314,Z3774,Z314,Z314⟩,⟨(R u93 Z1299 93),(R Z5216 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2083,Z5768,Z2083,Z2083⟩,⟨Z2958,(R Z7646 u24 24),Z2958,Z2958⟩⟩,⟨⟨(R u76 Z548 76),(R Z4228 u79 79),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1441,(R (R Z5305 u79 79) u112 112),Z1441,Z1441⟩,⟨(R u109 Z2321 109),(R Z6451 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3049,(R (R Z7797 u44 44) u108 108),Z3049,Z3049⟩⟩,⟨⟨Z945,Z4443,Z945,Z945⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5458 u96 96),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z6849 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3596,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1122,(R Z4656 u112 112),Z1122,Z1122⟩,⟨Z1924,(R Z5661 u96 96),Z1924,Z1924⟩,⟨(R Z2781 u120 120),(R Z7510 u24 24),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u72 Z389 72),Z3856,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1342,(R Z5235 u79 79),Z1342,Z1342⟩,⟨Z2156,(R Z5810 u112 112),Z2156,Z2156⟩,⟨Z2984,(R (R Z7677 u24 24) u64 64),Z2984,Z2984⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4252 u79 79),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1474 29),(R Z5347 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6631 u44 44) u108 108),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3091,(R Z7847 u64 64),Z3091,Z3091⟩⟩,⟨⟨Z983,Z4475,Z983,Z983⟩,⟨Z1736,(R Z5521 u96 96),Z1736,Z1736⟩,⟨(R u49 Z2577 49),Z6954,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3428,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1016,(R Z4528 u96 96),Z1016,Z1016⟩,⟨Z1799,(R Z5567 u112 112),Z1799,Z1799⟩,⟨(R u56 Z2645 56),(R Z7127 u64 64),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u76 Z181 76),Z3677,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1175,(R Z4702 u112 112),Z1175,Z1175⟩,⟨Z1974,(R (R Z5712 u96 96) u112 112),Z1974,Z1974⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7575 u24 24),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u14 Z466 14),Z3884,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1383,(R (R Z5259 u79 79) u96 96),Z1383,Z1383⟩,⟨Z2209,Z5999,Z2209,Z2209⟩,⟨Z3007,Z7718,Z3007,Z3007⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4328 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5380,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6794 u24 24),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1036,(R Z4548 u96 96),Z1036,Z1036⟩,⟨Z1834,(R Z5602 u96 96),Z1834,Z1834⟩,⟨(R Z2680 u120 120),(R Z7232 u24 24),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u14 Z265 14),Z3741,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u72 Z1239 72),(R Z5202 u79 79),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u39 Z2031 39),(R Z5740 u96 96),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2921 113),(R Z7622 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z528,(R Z4204 u79 79),Z528,Z528⟩,⟨Z1414,(R Z5282 u79 79),Z1414,Z1414⟩,⟨(R u45 Z2302 45),Z6378,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3033,(R (R Z7751 u44 44) u108 108),Z3033,Z3033⟩⟩,⟨⟨Z925,(R Z4404 u112 112),Z925,Z925⟩,⟨(R u29 Z1557 29),Z5428,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),(R Z6826 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z88,Z3563,Z88,Z88⟩,⟨(R u93 Z1082 93),Z4600,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1869 u108 108),(R Z5638 u112 112),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2747 56),(R (R Z7381 u44 44) u108 108),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u39 Z318 39),Z3826,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1316,(R Z5221 u79 79),Z1316,Z1316⟩,⟨(R u109 Z2110 109),Z5777,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2964,(R Z7654 u24 24),Z2964,Z2964⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4233 u79 79) u112 112),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1448,(R Z5312 u79 79),Z1448,Z1448⟩,⟨(R u109 Z2325 109),(R (R Z6492 u24 24) u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3061,(R (R (R Z7802 u44 44) u64 64) u108 108),Z3061,Z3061⟩⟩,⟨⟨Z959,(R Z4450 u112 112),Z959,Z959⟩,⟨Z1659,(R Z5463 u96 96),Z1659,Z1659⟩,⟨(R u49 Z2531 49),Z6859,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1138,Z4671,Z1138,Z1138⟩,⟨Z1940,Z5669,Z1940,Z1940⟩,⟨(R Z2786 u120 120),Z7517,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3861,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1353,(R Z5240 u79 79),Z1353,Z1353⟩,⟨Z2161,(R Z5846 u112 112),Z2161,Z2161⟩,⟨Z2988,(R (R Z7684 u24 24) u64 64),Z2988,Z2988⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4270 u96 96),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1484 93),(R Z5352 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),(R (R Z6639 u44 44) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3100⟩,⟨⟨Z988,Z4491,Z988,Z988⟩,⟨Z1752,(R Z5533 u96 96),Z1752,Z1752⟩,⟨(R u49 Z2590 49),Z6996,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3455,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1020,(R Z4532 u96 96),Z1020,Z1020⟩,⟨(R Z1814 u103 103),(R Z5579 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2662,(R (R Z7145 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨(R u76 Z187 76),Z3706,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1183,(R Z4706 u112 112),Z1183,Z1183⟩,⟨(R u39 Z1984 39),(R Z5718 u96 96),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2843 56),(R (R Z7581 u44 44) u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z483 u12 12),Z3922,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1400,(R (R Z5265 u79 79) u96 96),Z1400,Z1400⟩,⟨Z2215,Z6014,Z2215,Z2215⟩,⟨Z3020,(R Z7729 u64 64),Z3020,Z3020⟩⟩,⟨⟨Z896,(R Z4351 u112 112),Z896,Z896⟩,⟨(R u29 Z1507 29),(R Z5398 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2490 49),(R Z6805 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3197⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3512,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1040,(R Z4552 u96 96),Z1040,Z1040⟩,⟨(R Z1843 u44 44),(R Z5607 u96 96),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2708 113),Z7259,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3760,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1261 29),(R Z5207 u79 79),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R (R Z5745 u96 96) u112 112),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u113 Z2939 113),(R Z7637 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z532,(R (R Z4209 u79 79) u96 96),Z532,Z532⟩,⟨Z1420,(R Z5295 u79 79),Z1420,Z1420⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6403 u24 24),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3038,(R Z7775 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z930,(R Z4425 u96 96),Z930,Z930⟩,⟨(R u29 Z1567 29),(R Z5438 u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),Z6833,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3243⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1101,(R Z4604 u112 112),Z1101,Z1101⟩,⟨(R u45 Z1879 45),Z5650,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2754,Z7495,Z2754,Z2754⟩⟩,⟨⟨(R u72 Z329 72),Z3831,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1323,(R Z5225 u79 79),Z1323,Z1323⟩,⟨(R u109 Z2122 109),(R Z5782 u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2970,(R Z7662 u24 24),Z2970,Z2970⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4242 u79 79),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u76 Z1455 76),Z5328,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2330 45),(R (R Z6507 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z7816 u64 64),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z968,Z4462,Z968,Z968⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5494 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z6864 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3318⟩⟩,⟨⟨⟨Z151,Z3620,Z151,Z151⟩,⟨Z1144,(R Z4675 u112 112),Z1144,Z1144⟩,⟨Z1948,Z5677,Z1948,Z1948⟩,⟨(R u56 Z2792 56),(R (R Z7532 u44 44) u108 108),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u72 Z398 72),Z3868,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1357,(R Z5245 u79 79),Z1357,Z1357⟩,⟨Z2180,(R Z5866 u112 112),Z2180,Z2180⟩,⟨Z2992,Z7692,Z2992,Z2992⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4293 u112 112),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1489 93),Z5361,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R (R Z6651 u44 44) u64 64) u108 108),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,(R Z3104 u108 108)⟩,⟨⟨Z993,(R Z4496 u112 112),Z993,Z993⟩,⟨Z1759,(R Z5539 u96 96),Z1759,Z1759⟩,⟨(R u113 Z2604 113),Z7054,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3462,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,(R (R Z4536 u96 96) u112 112),Z1025,Z1025⟩,⟨Z1819,Z5589,Z1819,Z1819⟩,⟨Z2669,(R Z7176 u24 24),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z206 1),Z3715,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1196,Z4727,Z1196,Z1196⟩,⟨(R u39 Z1990 39),(R Z5723 u96 96),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7585,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4190 u79 79),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1406,(R Z5270 u79 79),Z1406,Z1406⟩,⟨(R Z2237 u108 108),(R Z6166 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3024,Z7737,Z3024,Z3024⟩⟩,⟨⟨Z906,Z4370,Z906,Z906⟩,⟨(R u93 Z1531 93),(R Z5411 u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2497 49),Z6813,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3528,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1050 29),(R Z4571 u112 112),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1848,Z5614,Z1848,Z1848⟩,⟨(R u113 Z2720 113),(R Z7308 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3764,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1286 93),(R (R Z5211 u79 79) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2044 56),(R Z5752 u96 96),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2949,(R (R Z7642 u24 24) u64 64),Z2949,Z2949⟩⟩,⟨⟨(R u76 Z541 76),(R Z4216 u79 79),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1428,(R Z5300 u79 79),Z1428,Z1428⟩,⟨(R u109 Z2316 109),(R (R Z6423 u44 44) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3044,(R (R Z7779 u44 44) u108 108),Z3044,Z3044⟩⟩,⟨⟨Z934,Z4431,Z934,Z934⟩,⟨(R u93 Z1592 93),Z5452,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2519 113),(R (R Z6841 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3255⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3582,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1117 u24 24),Z4652,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z1905 109),(R Z5656 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,(R (R (R Z7505 u24 24) u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3850,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1330,(R (R Z5230 u79 79) u112 112),Z1330,Z1330⟩,⟨Z2144,(R Z5797 u112 112),Z2144,Z2144⟩,⟨Z2978,(R (R (R Z7671 u24 24) u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4247 u79 79),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1469 29),Z5340,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2334 45),(R (R Z6574 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3082,(R (R Z7830 u44 44) u108 108),Z3082,Z3082⟩⟩,⟨⟨Z979,(R Z4469 u96 96),Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5502 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2555 113),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3323⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3641,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1148,Z4686,Z1148,Z1148⟩,⟨Z1962,(R Z5699 u112 112),Z1962,Z1962⟩,⟨(R u56 Z2796 56),Z7552,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u1 Z414 1),Z3876,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1368,(R Z5249 u79 79),Z1368,Z1368⟩,⟨(R Z2185 u108 108),Z5974,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2996,(R Z7704 u64 64),Z2996,Z2996⟩⟩,⟨⟨Z830,Z4311,Z830,Z830⟩,⟨(R u93 Z1494 93),(R Z5366 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2394 45),Z6734,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z1003,(R Z4513 u96 96),Z1003,Z1003⟩,⟨Z1763,Z5548,Z1763,Z1763⟩,⟨(R u113 Z2614 113),Z7091,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3418,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1011 u24 24),(R Z4525 u96 96),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u39 Z1783 39),(R Z5554 u112 112),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u56 Z2633 56),(R Z7116 u24 24),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R u76 Z175 76),Z3656,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1171 u24 24),(R Z4698 u112 112),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1971,(R Z5708 u96 96),Z1971,Z1971⟩,⟨Z2831,(R Z7567 u24 24),Z2831,Z2831⟩⟩,⟨⟨Z455,Z3881,Z455,Z455⟩,⟨Z1380,(R Z5256 u79 79),Z1380,Z1380⟩,⟨Z2203,Z5986,Z2203,Z2203⟩,⟨Z3003,(R (R Z7715 u44 44) u108 108),Z3003,Z3003⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4322,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1500,(R Z5372 u96 96),Z1500,Z1500⟩,⟨(R u109 Z2420 109),(R Z6767 u24 24),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1032,(R Z4545 u96 96),Z1032,Z1032⟩,⟨Z1828,(R Z5598 u96 96),Z1828,Z1828⟩,⟨(R Z2677 u120 120),Z7216,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u14 Z255 14),Z3733,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1228,(R (R Z5197 u79 79) u96 96),Z1228,Z1228⟩,⟨(R u39 Z2001 39),(R Z5736 u96 96),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u49 Z2895 49),(R Z7611 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z512,(R Z4201 u79 79),Z512,Z512⟩,⟨Z1411,(R Z5278 u79 79),Z1411,Z1411⟩,⟨(R u45 Z2297 45),Z6366,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3030,(R (R Z7748 u44 44) u108 108),Z3030,Z3030⟩⟩,⟨⟨Z922,(R Z4401 u112 112),Z922,Z922⟩,⟨(R u29 Z1554 29),Z5422,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),(R Z6821 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3540,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1070 93),Z4587,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1866 u108 108),Z5623,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2738 56),(R Z7341 u24 24),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u39 Z315 39),Z3801,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1304,(R (R Z5217 u79 79) u112 112),Z1304,Z1304⟩,⟨(R u45 Z2084 45),Z5772,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2959,(R Z7649 u24 24),Z2959,Z2959⟩⟩,⟨⟨Z554,(R Z4230 u79 79),Z554,Z554⟩,⟨(R u76 Z1442 76),(R (R Z5306 u79 79) u112 112),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2322 109),(R Z6452 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3052,(R (R Z7798 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z953,Z4446,Z953,Z953⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5459 u96 96) u112 112),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2527 49),(R Z6855 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1128,Z4662,Z1128,Z1128⟩,⟨Z1930,(R Z5662 u96 96),Z1930,Z1930⟩,⟨(R Z2782 u120 120),(R (R Z7511 u24 24) u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3857,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1348,(R (R Z5236 u79 79) u96 96),Z1348,Z1348⟩,⟨(R Z2157 u44 44),(R Z5838 u112 112),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2985,(R Z7678 u24 24),Z2985,Z2985⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4261,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1476 29),Z5349,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6634 u44 44) u108 108),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3093,(R Z7850 u64 64),Z3093,Z3093⟩⟩,⟨⟨Z984,Z4476,Z984,Z984⟩,⟨Z1737,(R Z5527 u112 112),Z1737,Z1737⟩,⟨(R u49 Z2579 49),(R Z6971 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1017,(R Z4529 u96 96),Z1017,Z1017⟩,⟨Z1800,(R Z5572 u112 112),Z1800,Z1800⟩,⟨(R u56 Z2646 56),(R (R Z7130 u44 44) u108 108),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u76 (R u72 Z184 72) 76),Z3679,(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨Z1179,(R Z4703 u112 112),Z1179,Z1179⟩,⟨Z1975,(R Z5714 u96 96),Z1975,Z1975⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7576 u24 24),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u14 Z476 14),Z3885,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1384,(R (R Z5261 u79 79) u96 96),Z1384,Z1384⟩,⟨(R Z2210 u44 44),(R (R Z6002 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3008,Z7719,Z3008,Z3008⟩⟩,⟨⟨Z883,Z4345,Z883,Z883⟩,⟨(R u29 Z1504 29),Z5381,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6795,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3183⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1037,(R Z4549 u96 96),Z1037,Z1037⟩,⟨Z1837,(R (R Z5603 u96 96) u112 112),Z1837,Z1837⟩,⟨(R u49 Z2687 49),(R Z7236 u24 24),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3756,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R (R Z1249 u96 96) u120 120),(R (R Z5203 u79 79) u112 112),(R (R Z1249 u96 96) u120 120),(R (R Z1249 u96 96) u120 120)⟩,⟨(R u39 Z2032 39),(R Z5741 u96 96),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2927 113),(R Z7626 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z529,(R Z4206 u79 79),Z529,Z529⟩,⟨Z1415,(R Z5283 u79 79),Z1415,Z1415⟩,⟨(R u45 Z2303 45),Z6379,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3034,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3034,Z3034⟩⟩,⟨⟨Z926,Z4412,Z926,Z926⟩,⟨(R u29 Z1564 29),Z5430,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),(R Z6827 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3564,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1083 93),(R Z4601 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1870 u108 108),(R Z5644 u112 112),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2748 56),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u39 Z319 39),Z3827,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1317,(R Z5222 u79 79),Z1317,Z1317⟩,⟨(R u109 Z2115 109),Z5778,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2965,(R (R Z7659 u24 24) u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4234 u79 79) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1449 76),(R Z5316 u96 96),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2326 109),Z6498,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3067,(R Z7807 u64 64),Z3067,Z3067⟩⟩,⟨⟨Z960,(R Z4451 u112 112),Z960,Z960⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5468 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),Z6861,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3617,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1139,Z4672,Z1139,Z1139⟩,⟨Z1943,Z5670,Z1943,Z1943⟩,⟨Z2787,Z7518,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z395 72),Z3863,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1354,(R Z5241 u79 79),Z1354,Z1354⟩,⟨Z2170,(R Z5854 u112 112),Z2170,Z2170⟩,⟨Z2989,(R (R Z7686 u24 24) u64 64),Z2989,Z2989⟩⟩,⟨⟨Z741,(R Z4271 u96 96),Z741,Z741⟩,⟨(R u93 Z1485 93),Z5353,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R Z6642 u44 44) u108 108),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(R Z3101 u108 108)⟩,⟨⟨Z989,(R Z4493 u112 112),Z989,Z989⟩,⟨Z1753,(R Z5535 u96 96),Z1753,Z1753⟩,⟨(R u49 Z2591 49),(R (R Z7009 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1021,(R (R Z4533 u96 96) u112 112),Z1021,Z1021⟩,⟨Z1815,(R Z5580 u112 112),Z1815,Z1815⟩,⟨Z2663,Z7148,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z195 1),Z3707,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1187,(R Z4707 u112 112),Z1187,Z1187⟩,⟨(R u39 Z1986 39),(R Z5719 u96 96),(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u56 Z2846 56),Z7582,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u76 Z488 76),Z3923,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1401,(R (R Z5266 u79 79) u96 96),Z1401,Z1401⟩,⟨Z2232,Z6114,Z2232,Z2232⟩,⟨Z3021,(R Z7731 u64 64),Z3021,Z3021⟩⟩,⟨⟨Z897,(R Z4352 u112 112),Z897,Z897⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5403 u112 112),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2493 49),(R Z6806 u24 24),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3198⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3517,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1041,Z4556,Z1041,Z1041⟩,⟨(R Z1844 u44 44),Z5608,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2713 113),(R (R Z7275 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z283,Z3761,Z283,Z283⟩,⟨(R u29 Z1267 29),(R Z5208 u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R Z5746 u96 96) u112 112),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z2942,(R Z7638 u24 24),Z2942,Z2942⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4210 u79 79) u96 96),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1422,(R Z5296 u79 79),Z1422,Z1422⟩,⟨(R u109 Z2313 109),(R Z6404 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3041,(R (R Z7776 u44 44) u108 108),Z3041,Z3041⟩⟩,⟨⟨Z931,(R Z4426 u96 96),Z931,Z931⟩,⟨(R u29 Z1568 29),Z5441,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2516 113),Z6834,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3244⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3575,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1105,Z4614,Z1105,Z1105⟩,⟨(R u45 Z1880 45),Z5652,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2759,Z7496,Z2759,Z2759⟩⟩,⟨⟨(R u72 Z332 72),Z3832,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1327,(R Z5226 u79 79),Z1327,Z1327⟩,⟨(R u109 Z2128 109),Z5786,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2973,(R Z7663 u24 24),Z2973,Z2973⟩⟩,⟨⟨(R u76 Z599 76),(R Z4243 u79 79),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u76 Z1459 76),(R Z5329 u96 96),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u45 Z2331 45),(R (R Z6542 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R (R Z7822 u44 44) u64 64) u108 108),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z969,Z4465,Z969,Z969⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5498,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z6865 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3319⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3632,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1145,(R Z4676 u112 112),Z1145,Z1145⟩,⟨Z1949,(R Z5688 u112 112),Z1949,Z1949⟩,⟨(R u56 (R u39 Z2793 39) 56),(R (R Z7539 u44 44) u108 108),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z3873,(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨Z1358,(R Z5246 u79 79),Z1358,Z1358⟩,⟨Z2182,(R Z5867 u112 112),Z2182,Z2182⟩,⟨Z2993,(R Z7696 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4294 u112 112),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1490 93),Z5362,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z997,Z4502,Z997,Z997⟩,⟨Z1760,(R Z5540 u96 96),Z1760,Z1760⟩,⟨(R u113 Z2605 113),(R Z7056 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3463,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1026,(R Z4541 u96 96),Z1026,Z1026⟩,⟨Z1821,Z5591,Z1821,Z1821⟩,⟨Z2670,(R Z7203 u24 24),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z221 65),Z3716,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1197,(R Z5193 u79 79),Z1197,Z1197⟩,⟨(R u39 Z1993 39),(R Z5724 u96 96),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7587 u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4193 u79 79),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1407,(R (R Z5272 u79 79) u112 112),Z1407,Z1407⟩,⟨(R Z2238 u108 108),(R (R Z6206 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3025,(R Z7740 u64 64),Z3025,Z3025⟩⟩,⟨⟨Z907,Z4372,Z907,Z907⟩,⟨(R u93 Z1533 93),Z5415,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2502 49),(R Z6817 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3206⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3531,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1051 29),(R Z4572 u112 112),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1850,Z5615,Z1850,Z1850⟩,⟨Z2731,(R Z7320 u24 24),Z2731,Z2731⟩⟩,⟨⟨Z292,Z3765,Z292,Z292⟩,⟨(R u93 Z1287 93),(R Z5212 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2047 56),Z5755,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2950,(R Z7643 u24 24),Z2950,Z2950⟩⟩,⟨⟨(R u76 Z542 76),(R Z4220 u79 79),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1431,(R Z5301 u79 79),Z1431,Z1431⟩,⟨(R u109 Z2317 109),Z6426,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3045,(R (R Z7780 u44 44) u108 108),Z3045,Z3045⟩⟩,⟨⟨Z936,Z4432,Z936,Z936⟩,⟨(R u93 Z1594 93),(R Z5454 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2521 113),Z6843,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3258⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3585,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1118 u24 24),(R Z4653 u112 112),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z1906 109),(R Z5657 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2777,(R Z7506 u24 24),Z2777,Z2777⟩⟩,⟨⟨(R u72 Z386 72),Z3852,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1333,(R Z5232 u79 79),Z1333,Z1333⟩,⟨Z2145,(R Z5802 u112 112),Z2145,Z2145⟩,⟨Z2979,(R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4248 u79 79),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1470 29),(R Z5341 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2335 45),(R (R Z6575 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3083,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3083,Z3083⟩⟩,⟨⟨Z980,(R Z4470 u96 96),Z980,Z980⟩,⟨Z1712,Z5506,Z1712,Z1712⟩,⟨(R u113 Z2556 113),Z6869,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3325⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3644,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1160,Z4688,Z1160,Z1160⟩,⟨Z1963,(R Z5700 u112 112),Z1963,Z1963⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7556 u64 64),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3877,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,(R Z5251 u79 79),Z1369,Z1369⟩,⟨(R Z2186 u108 108),Z5978,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2997,(R (R Z7705 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4313,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1496 93),(R Z5367 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),Z6737,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z1004,(R Z4515 u96 96),Z1004,Z1004⟩,⟨Z1765,Z5549,Z1765,Z1765⟩,⟨(R u113 Z2615 113),Z7093,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3424,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1014 u24 24),(R Z4526 u96 96),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1785,Z5556,Z1785,Z1785⟩,⟨(R u56 Z2634 56),(R (R Z7117 u24 24) u64 64),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u76 (R u72 Z178 72) 76),Z3672,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R Z1172 u24 24),(R Z4699 u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1972,(R Z5710 u96 96),Z1972,Z1972⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R (R Z7571 u24 24) u44 44) u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z459,Z3882,Z459,Z459⟩,⟨Z1381,(R Z5257 u79 79),Z1381,Z1381⟩,⟨Z2204,Z5994,Z2204,Z2204⟩,⟨Z3005,(R (R Z7716 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4325 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1501 29),Z5373,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6768,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨Z35,Z3489,Z35,Z35⟩,⟨Z1033,(R Z4546 u96 96),Z1033,Z1033⟩,⟨Z1830,(R Z5599 u96 96),Z1830,Z1830⟩,⟨Z2678,(R Z7226 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R u14 Z256 14),Z3735,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u72 Z1230 72),(R Z5199 u79 79),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u39 Z2002 39),(R Z5737 u96 96),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u49 Z2907 49),(R (R (R Z7617 u44 44) u64 64) u108 108),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z524,(R Z4202 u79 79),Z524,Z524⟩,⟨Z1412,(R Z5279 u79 79),Z1412,Z1412⟩,⟨(R u45 Z2298 45),Z6368,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3031,(R (R Z7749 u44 44) u108 108),Z3031,Z3031⟩⟩,⟨⟨Z923,(R Z4402 u112 112),Z923,Z923⟩,⟨(R u29 Z1555 29),Z5425,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),(R (R (R Z6822 u24 24) u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3542,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1076 93),Z4588,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1867,Z5624,Z1867,Z1867⟩,⟨(R u56 Z2745 56),(R (R Z7342 u24 24) u64 64),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u39 Z316 39),Z3811,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1307,(R Z5219 u79 79),Z1307,Z1307⟩,⟨(R u45 Z2089 45),(R Z5774 u112 112),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2961,(R Z7652 u24 24),Z2961,Z2961⟩⟩,⟨⟨Z558,(R Z4231 u79 79),Z558,Z558⟩,⟨Z1443,(R Z5310 u79 79),Z1443,Z1443⟩,⟨(R u109 Z2323 109),(R (R (R Z6466 u24 24) u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3054,(R (R Z7799 u44 44) u108 108),Z3054,Z3054⟩⟩,⟨⟨Z954,Z4447,Z954,Z954⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5461 u96 96),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z6856 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1133,Z4663,Z1133,Z1133⟩,⟨Z1936,Z5666,Z1936,Z1936⟩,⟨(R Z2783 u120 120),Z7513,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u72 Z392 72),Z3858,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1350,(R Z5237 u79 79),Z1350,Z1350⟩,⟨(R Z2158 u44 44),(R Z5844 u112 112),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2986,(R (R Z7681 u24 24) u64 64),Z2986,Z2986⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4263,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1477 29),Z5350,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2360 109),(R (R Z6635 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3096⟩,⟨⟨Z985,Z4486,Z985,Z985⟩,⟨Z1749,Z5529,Z1749,Z1749⟩,⟨(R u49 Z2588 49),(R (R Z6981 u24 24) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,(R Z4530 u96 96),Z1018,Z1018⟩,⟨(R Z1812 u103 103),Z5576,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 Z2647 56),Z7132,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u76 (R u72 Z185 72) 76),Z3680,(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨Z1180,(R Z4704 u112 112),Z1180,Z1180⟩,⟨Z1976,(R Z5715 u96 96),Z1976,Z1976⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7577 u24 24) u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u14 Z477 14),Z3886,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1385,(R (R Z5262 u79 79) u96 96),Z1385,Z1385⟩,⟨(R Z2211 u44 44),(R (R Z6003 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3009,(R Z7722 u64 64),Z3009,Z3009⟩⟩,⟨⟨Z894,(R Z4349 u112 112),Z894,Z894⟩,⟨(R u29 Z1505 29),(R Z5385 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6800,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3195⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1038,(R Z4550 u96 96),Z1038,Z1038⟩,⟨(R Z1839 u44 44),(R Z5605 u96 96),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2688 49),(R (R Z7237 u24 24) u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3758,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1254,(R Z5205 u79 79),Z1254,Z1254⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z5742 u96 96),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u113 Z2928 113),(R Z7634 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z530,(R Z4207 u79 79),Z530,Z530⟩,⟨Z1417,(R Z5284 u79 79),Z1417,Z1417⟩,⟨(R u45 Z2304 45),(R Z6398 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3035,(R Z7758 u64 64),Z3035,Z3035⟩⟩,⟨⟨Z927,Z4421,Z927,Z927⟩,⟨(R u29 Z1565 29),(R Z5432 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),(R (R Z6828 u24 24) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3566,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1091,(R Z4602 u112 112),Z1091,Z1091⟩,⟨Z1871,(R Z5645 u112 112),Z1871,Z1871⟩,⟨(R u56 Z2749 56),(R Z7489 u24 24),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u39 Z320 39),Z3829,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1321,(R Z5223 u79 79),Z1321,Z1321⟩,⟨(R u109 Z2116 109),(R Z5780 u112 112),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2967,(R (R (R Z7660 u24 24) u44 44) u108 108),Z2967,Z2967⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4235 u79 79) u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1453 76),Z5317,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2328 109),Z6499,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3073 u44 44) u64 64),Z7809,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z962,(R Z4452 u112 112),Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5476 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6862 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨Z139,Z3618,Z139,Z139⟩,⟨Z1142,(R Z4673 u112 112),Z1142,Z1142⟩,⟨Z1945,Z5671,Z1945,Z1945⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z7521 u64 64),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z3864,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1355,(R (R Z5242 u79 79) u112 112),Z1355,Z1355⟩,⟨Z2171,(R Z5855 u112 112),Z2171,Z2171⟩,⟨Z2990,(R (R Z7687 u24 24) u64 64),Z2990,Z2990⟩⟩,⟨⟨Z742,(R Z4272 u96 96),Z742,Z742⟩,⟨(R u93 Z1486 93),Z5354,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,(R (R Z6643 u44 44) u108 108),Z2382,Z2382⟩,(R Z3102 u108 108)⟩,⟨⟨Z991,(R Z4494 u112 112),Z991,Z991⟩,⟨Z1755,(R Z5536 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2602 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1022,(R (R Z4534 u96 96) u112 112),Z1022,Z1022⟩,⟨(R Z1817 u103 103),(R Z5587 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2664,(R (R Z7153 u44 44) u108 108),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z200 1),Z3708,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1193,(R Z4708 u112 112),Z1193,Z1193⟩,⟨(R u39 Z1987 39),(R (R Z5720 u96 96) u112 112),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2852 56),Z7583,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u76 Z489 76),Z3947,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1402,(R (R Z5267 u79 79) u96 96),Z1402,Z1402⟩,⟨Z2235,Z6126,Z2235,Z2235⟩,⟨Z3022,(R (R Z7734 u44 44) u108 108),Z3022,Z3022⟩⟩,⟨⟨Z901,Z4358,Z901,Z901⟩,⟨(R u29 Z1509 29),(R Z5409 u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2494 49),Z6807,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3199⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1042,Z4564,Z1042,Z1042⟩,⟨Z1845,Z5611,Z1845,Z1845⟩,⟨(R u113 Z2714 113),(R (R (R Z7277 u44 44) u64 64) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3762,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1278,(R Z5209 u79 79),Z1278,Z1278⟩,⟨Z2041,(R Z5750 u96 96),Z2041,Z2041⟩,⟨Z2946,(R Z7639 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4211 u79 79) u96 96),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1424,(R Z5297 u79 79),Z1424,Z1424⟩,⟨(R u109 Z2314 109),Z6406,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3042,(R (R Z7777 u44 44) u108 108),Z3042,Z3042⟩⟩,⟨⟨Z932,(R Z4427 u96 96),Z932,Z932⟩,⟨(R u29 Z1569 29),(R Z5443 u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2517 113),Z6835,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3245⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3578,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,Z4650,Z1114,Z1114⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5653 u96 96),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2768,(R Z7500 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3835,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1328,(R Z5228 u79 79),Z1328,Z1328⟩,⟨Z2133,Z5787,Z2133,Z2133⟩,⟨Z2975,(R (R Z7666 u24 24) u64 64),Z2975,Z2975⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4244 u79 79),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1461 u96 96),(R Z5335 u112 112),(R Z1461 u96 96),(R Z1461 u96 96)⟩,⟨(R u45 Z2332 45),(R (R Z6543 u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z7825 u44 44) u108 108),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z970,Z4466,Z970,Z970⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5500 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z6866 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3320⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3633,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1146,Z4683,Z1146,Z1146⟩,⟨Z1951,Z5690,Z1951,Z1951⟩,⟨(R u56 Z2794 56),(R (R Z7547 u44 44) u108 108),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u72 Z402 72),Z3874,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1359,(R (R Z5247 u79 79) u96 96),Z1359,Z1359⟩,⟨(R Z2183 u108 108),(R Z5868 u112 112),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2994,Z7697,Z2994,Z2994⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4295 u112 112),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1491 93),(R Z5363 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),Z6658,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z998,Z4506,Z998,Z998⟩,⟨Z1761,(R Z5541 u96 96),Z1761,Z1761⟩,⟨(R u113 Z2612 113),Z7084,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3464,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1027,(R Z4542 u96 96),Z1027,Z1027⟩,⟨Z1822,(R Z5593 u112 112),Z1822,Z1822⟩,⟨Z2674,Z7210,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z233 65),Z3719,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1198,(R Z5194 u79 79),Z1198,Z1198⟩,⟨(R u39 Z1996 39),(R Z5732 u96 96),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7598 u44 44) u108 108),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4196 u79 79),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1408,(R Z5274 u79 79),Z1408,Z1408⟩,⟨(R Z2239 u108 108),Z6350,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3026,(R (R Z7741 u44 44) u108 108),Z3026,Z3026⟩⟩,⟨⟨Z908,(R Z4377 u96 96),Z908,Z908⟩,⟨(R u93 Z1535 93),Z5417,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),(R Z6818 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3207⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3533,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1056 29),Z4580,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1854,Z5616,Z1854,Z1854⟩,⟨Z2734,(R Z7332 u24 24),Z2734,Z2734⟩⟩,⟨⟨(R Z298 u78 78),Z3767,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1292 93),(R Z5213 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u72 Z2069 72),Z5758,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2952,(R Z7644 u24 24),Z2952,Z2952⟩⟩,⟨⟨(R u76 Z546 76),(R Z4226 u79 79),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R Z1434 u12 12),(R Z5302 u79 79),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2318 109),(R Z6446 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3046,(R (R (R Z7781 u44 44) u64 64) u108 108),Z3046,Z3046⟩⟩,⟨⟨Z941,Z4434,Z941,Z941⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5455 u96 96),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2522,Z6844,Z2522,Z2522⟩,Z3259⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1119 u24 24),(R Z4654 u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z1917 109),(R (R Z5658 u96 96) u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2778,(R Z7507 u24 24),Z2778,Z2778⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z3854,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1335,(R Z5233 u79 79),Z1335,Z1335⟩,⟨Z2146,(R Z5808 u112 112),Z2146,Z2146⟩,⟨Z2982,(R Z7673 u24 24),Z2982,Z2982⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4250 u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1472 29),Z5342,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6598 u64 64),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3087,(R Z7836 u64 64),Z3087,Z3087⟩⟩,⟨⟨Z981,(R Z4471 u96 96),Z981,Z981⟩,⟨Z1723,(R Z5510 u96 96),Z1723,Z1723⟩,⟨(R u113 Z2557 113),(R Z6873 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3326⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3645,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1167,Z4691,Z1167,Z1167⟩,⟨Z1966,(R Z5701 u112 112),Z1966,Z1966⟩,⟨(R u39 Z2804 39),(R Z7560 u64 64),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u65 Z446 65),Z3878,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,(R Z5252 u79 79),Z1370,Z1370⟩,⟨Z2187,(R Z5982 u24 24),Z2187,Z2187⟩,⟨Z2998,Z7706,Z2998,Z2998⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4316,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1497 93),(R (R Z5368 u96 96) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6742,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z1005,(R Z4516 u96 96),Z1005,Z1005⟩,⟨(R u39 Z1770 39),Z5550,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2616 113),(R Z7095 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3412⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36717 ok36717)
